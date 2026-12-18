module

public import J2.Twenty345.Twins.Clock

/-! # A relation between the two exterior logarithmic derivatives -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} {j : ι} {α β : A} {R : Type*} [CommRing R] {φ : A →+* R}

def weighted (s : Finset ι) (x : ι → A) (m : ι → ℕ) :=
  ∏ k ∈ s, (X-C (x k))^exponent (m k)

theorem weight_unit (ht : t = fibre s (red x) z) (ha : residue A a = z) (m : ι → ℕ) :
    IsUnit ((weighted (s \ t) x m).eval a) := by
  rw [← residue_ne_zero_iff_isUnit,weighted,eval_prod,map_prod]
  simp only [eval_pow,eval_sub,eval_X,eval_C,map_pow,map_sub,ha]
  exact ht.symm ▸ outer_ne s x m z

theorem phase_exact (h : Center t x y m u a d i j) (ht : t ⊆ s)
    (l : Law s x m B) (hb : B.natDegree = 0) :
    ∃ H : Polynomial A, ConstantUnit H ∧
      phase t y m i*(weighted (s \ t) x m*H).eval (x i) =
      phase t y m j*(weighted (s \ t) x m*H).eval (x j) := by
  obtain ⟨H,c,hH,_,he⟩ := l.values
  obtain ⟨hi,hm⟩ := h.left
  obtain ⟨hj,hn⟩ := h.right
  refine ⟨H,hH,?_⟩
  have hh := (he i (ht hi) hm).trans (he j (ht hj) hn).symm
  have hv : B.eval (x j) = B.eval (x i) := by rw [eq_C_of_natDegree_eq_zero hb,eval_C,eval_C]
  rw [h.toZoom.scale_phase ht hi hm,h.toZoom.scale_phase ht hj hn,hv] at hh
  rw [eval_mul,eval_mul]
  have hw (k : ι) : (weighted (s \ t) x m).eval (x k) = outer s t x m (x k) := by
    simp [weighted,outer,eval_prod]
  rw [hw,hw]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 7 (l.nonzero (ht hi) hm))
    (pow_ne_zero (size t m) h.ne))
  linear_combination hh

theorem phase_first (h : Center t x y m u a d i j) (ht : t = fibre s (red x) z)
    (ha : residue A a = z) (l : Law s x m B) (hb : B.natDegree = 0)
    (hw : Log (weighted (s \ t) x m) a β) (f : First φ d) :
    phase t (φ ∘ y) m i*(1+φ d*φ β*(φ ∘ y) i) =
    phase t (φ ∘ y) m j*(1+φ d*φ β*(φ ∘ y) j) := by
  obtain ⟨H,hH,he⟩ := phase_exact h (ht.symm ▸ fibre_sub _ _ _) l hb
  have hh := congrArg φ he
  have hl := hw.mul (Log.zero hH a)
  rw [add_zero] at hl
  rw [map_mul,map_mul,phase,phase,product_map,product_map,h.scale i h.left.1,h.scale j h.right.1,
    f.expand hl,f.expand hl] at hh
  have hu : IsUnit (φ ((weighted (s \ t) x m*H).eval a)) := by
    rw [eval_mul]
    exact ((weight_unit ht ha m).mul (hH.unit _)).map φ
  rw [mul_left_comm _ (φ ((weighted (s \ t) x m*H).eval a)),mul_left_comm (weightProduct ..)] at hh
  exact hu.mul_left_cancel hh

theorem equation [CharP (ResidueField A) 5] (p : Patch s x m u)
    (h : Center t x y m u a d i j) (ht : t = fibre s (red x) z)
    (ha : residue A a = z) (l : Law s x m B) (hb : B.natDegree = 0) (hu : u ∣ 5)
    (hv : Log (sites (s \ t) x) a α) (hw : Log (weighted (s \ t) x m) a β) :
    residue A (α+β) = 0 := by
  obtain ⟨v,_,he⟩ := h.scale_unit
  apply detect h.ne h.small ((pow_dvd_pow d (by decide : 2 ≤ 4)).trans
    ((show d^4 ∣ u from ⟨v,he⟩).trans hu))
  intro R _ _ _ φ f
  obtain ⟨q,hq,hq'⟩ := clock_first p h.toZoom
    (by rw [shape_card h.form]; exact h.scale_unit) ht ha hv f
  have ht' : part t (φ ∘ y) m 3 = X^2-1 := by
    rw [← part_map,h.roots,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one]
  rw [map_add,mul_add]
  apply read h.form (h.unit φ) ht' h.left h.right (by simp [h.values]) hq
    (by rw [mul_pow,f.nil,zero_mul]) _ hq' (phase_first h ht ha l hb hw f)
  rw [mul_mul_mul_comm,← sq,f.nil,zero_mul]

end J2.Twenty345.Twins
