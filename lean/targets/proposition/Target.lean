import Mathlib

/-!
The affine group and replacement graph definitions are adapted from
ErdosGyarfasGarciaOrientationBase.lean in TrureTuring (Apache-2.0).
Source revision: 535a61d9363636db5c5fc9d172ae6101e76f057a.
-/

private def garciaScalarAut {p : ℕ} (x : (ZMod p)ˣ) : MulAut (Multiplicative (ZMod p)) :=
  (show ZMod p ≃+ ZMod p from
    { toFun := fun y => (x : ZMod p) * y
      invFun := fun y => (↑x⁻¹ : ZMod p) * y
      left_inv := by intro y; simp [-ZMod.inv_coe_unit]
      right_inv := by intro y; simp [-ZMod.inv_coe_unit]
      map_add' := by intro y z; exact mul_add _ _ _ }).toMultiplicative

private def garciaScalarAction {p : ℕ} : (ZMod p)ˣ →* MulAut (Multiplicative (ZMod p)) where
  toFun := garciaScalarAut
  map_one' := by ext y; simp [-ZMod.inv_coe_unit, garciaScalarAut]
  map_mul' := by intro x z; ext y; simp [-ZMod.inv_coe_unit, garciaScalarAut, mul_assoc]

private abbrev GarciaAffine (p : ℕ) :=
  SemidirectProduct (Multiplicative (ZMod p)) ((ZMod p)ˣ) garciaScalarAction

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private def garciaMultiplier (p : ℕ) [Fact (Nat.Prime p)] (a : ℕ) : (ZMod p)ˣ :=
  if h : (a : ZMod p) ≠ 0 then Units.mk0 (a : ZMod p) h else 1

/- The three incident edge types 0, 1, 2 represent t, g, g⁻¹. -/
private def garciaGenerator {p : ℕ} [Fact (Nat.Prime p)] (a : ℕ) (j : Fin 3) :
    GarciaAffine p :=
  if j = 0 then ⟨Multiplicative.ofAdd 0, -1⟩
  else if j = 1 then ⟨Multiplicative.ofAdd 1, garciaMultiplier p a⟩
  else (⟨Multiplicative.ofAdd 1, garciaMultiplier p a⟩ : GarciaAffine p)⁻¹

private def garciaInverseType (j : Fin 3) : Fin 3 :=
  if j = 0 then 0 else if j = 1 then 2 else 1

/- Number the vertices u, v, w, a, b, c, d of H₇ from 0 to 6. -/
private def garciaH7Edges : List (ℕ × ℕ) :=
  [(1, 3), (3, 4), (4, 2), (5, 1), (2, 6), (3, 5), (5, 0), (0, 6), (6, 4)]

private def garciaH15Edges : List (ℕ × ℕ) :=
  garciaH7Edges ++ garciaH7Edges.map (fun e => (e.1 + 7, e.2 + 7)) ++
    [(1, 8), (2, 14), (14, 9)]

private def garciaH15Adj (x y : Fin 15) : Prop :=
  (x.val, y.val) ∈ garciaH15Edges ∨ (y.val, x.val) ∈ garciaH15Edges

private instance : DecidableRel garciaH15Adj := by
  intro x y
  unfold garciaH15Adj
  infer_instance

private def garciaH15 : SimpleGraph (Fin 15) where
  Adj := garciaH15Adj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

/- Ports 0, 1, 2 are u = z, v = u_B, w = u_A. -/
private def garciaPort (j : Fin 3) : Fin 15 :=
  if j = 0 then 14 else if j = 1 then 7 else 0

private def garciaBase {p : ℕ} [Fact (Nat.Prime p)] (a : ℕ) : SimpleGraph (GarciaAffine p) :=
  SimpleGraph.mulCayley (Set.range (garciaGenerator a))

private def garciaReplacement {p : ℕ} [Fact (Nat.Prime p)] (a : ℕ)
    (tau : GarciaAffine p → (Fin 3 ≃ Fin 3)) : SimpleGraph (GarciaAffine p × Fin 15) :=
  SimpleGraph.fromRel (fun x y =>
    (x.1 = y.1 ∧ garciaH15.Adj x.2 y.2) ∨
    ((garciaBase a).Adj x.1 y.1 ∧ ∃ j : Fin 3,
      y.1 = x.1 * garciaGenerator a j ∧ x.2 = garciaPort (tau x.1 j) ∧
      y.2 = garciaPort (tau y.1 (garciaInverseType j)) ∧
      x.1 = y.1 * garciaGenerator a (garciaInverseType j)))

/-- Some compatible attachment assignment on one of the four normalized bases avoids
all simple cycles of length 64 in the H₁₅ replacement. -/
def wishpool_target_prop : Prop :=
  ∃ a : ℕ, a ∈ ({3, 8, 10, 11} : Finset ℕ) ∧
  ∃ sigma : GarciaAffine 29 → Fin 3, ∃ tau : GarciaAffine 29 → (Fin 3 ≃ Fin 3),
    (∀ x, tau x (sigma x) = 0) ∧
    ∀ x : GarciaAffine 29 × Fin 15, ∀ w : (garciaReplacement a tau).Walk x x,
      w.IsCycle → w.length ≠ 64
