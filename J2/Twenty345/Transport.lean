module

public import J2.Twenty345.Numerator

/-! # Transport of the power law through an arbitrary collision -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A}

theorem Zoom.scale_phase (h : Zoom t x y a d) (ht : t ⊆ s) (hi : i ∈ t) (hm : m i = 3) :
    phase s x m i =
      d^size t m*(outer s t x m (x i)*phase t y m i) := by
  rw [phase,product_outer ht hi,product_affine _ a d h.scale hi,mul_left_comm]
  simp only [Function.comp_apply,hm,show exponent 3 = 2 from rfl]
  rfl

theorem Zoom.factor (h : Zoom t x y a d) (ht : t = fibre s (red x) z)
    (hi : i ∈ t) (hm : m i = 3) :
    Associated (phase s x m i) (d^size t m * phase t y m i) := by
  have hh : IsUnit (outer s t x m (x i)) := by
    have hz := (mem_fibre.mp (ht ▸ hi : i ∈ fibre s (red x) z)).2
    rw [← residue_ne_zero_iff_isUnit,outer_same hz]
    exact ht.symm ▸ outer_ne s x m z
  rw [h.scale_phase (ht.symm ▸ fibre_sub _ _ _) hi hm,mul_comm (outer ..),← mul_assoc]
  exact (associated_mul_unit_right _ _ hh).symm

def blow (B : Polynomial A) (a d : A) := B.comp (C a+C d*X)

theorem eval_blow (B : Polynomial A) (a d b : A) : (blow B a d).eval b = B.eval (a+d*b) := by
  simp [blow,eval_comp]

theorem blow_degree (B : Polynomial A) (a : A) (hd : d ≠ 0) :
    (blow B a d).natDegree = B.natDegree := by
  rw [blow,natDegree_comp,natDegree_add_eq_right_of_natDegree_lt (by
    rw [natDegree_C_mul_X _ hd,natDegree_C]; decide),natDegree_C_mul_X _ hd,mul_one]

structure Lifted (B E : Polynomial A) (a d r : A) : Prop where
  ne : r ≠ 0
  eqn : blow B a d = C r*E

theorem Lifted.degree {r : A} {E : Polynomial A} (h : Lifted B E a d r) (hd : d ≠ 0) :
    E.natDegree = B.natDegree :=
  (natDegree_C_mul h.ne).symm.trans ((congrArg natDegree h.eqn.symm).trans (blow_degree B a hd))

theorem Lifted.value {r : A} {E : Polynomial A} (h : Lifted B E a d r)
    (f : Zoom t x y a d) (hi : i ∈ t) : B.eval (x i) = r * E.eval (y i) := by
  rw [f.scale i hi,← eval_blow,h.eqn,eval_mul,eval_C]

theorem Law.down (h : Law s x m B) (ht : t = fibre s (red x) z) (f : Zoom t x y a d)
    (hc : 0 < num t m 3) :
    ∃ r E, Lifted B E a d r ∧ Law t y m E := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hc
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  have hs : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have hn : blow B a d ≠ 0 := by
    intro he
    apply h.nonzero (hs hi) hm
    rw [f.scale i hi,← eval_blow,he,eval_zero]
  obtain ⟨r,E,hr,hE,he⟩ := content_factor hn
  have l : Lifted B E a d r := ⟨hr,he⟩
  obtain ⟨H,c,⟨b,hb,hH⟩,hc',hv⟩ := h.values
  let U : Polynomial A := ∏ j ∈ s \ t, (X-C (x j))^exponent (m j)
  let W := blow (U*H) a d
  have hw (j : ι) (hj : j ∈ t) :
      W.eval (y j) = outer s t x m (x j) * H.eval (x j) := by
    unfold W
    rw [eval_blow,← f.scale j hj,eval_mul]
    simp [U,outer,eval_prod]
  have hu : ConstantUnit W := by
    have hz := (f.center hi).symm.trans (mem_fibre.mp (ht ▸ hi : i ∈ fibre s (red x) z)).2
    refine ⟨(U.map (residue A)).eval z*b,mul_ne_zero ?_ hb,?_⟩
    · simp only [U,Polynomial.map_prod,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,
        eval_prod,eval_pow,eval_sub,eval_X,eval_C]
      exact ht.symm ▸ outer_ne s x m z
    simp [W,blow,Polynomial.map_comp,Polynomial.map_mul,f.small,hz,comp_C,hH]
  let value (j : ι) := E.eval (y j)^7 * phase t y m j * W.eval (y j)
  have hval (j) (hj : j ∈ t) (hm' : m j = 3) :
      (r^7*d^size t m) * value j = c := by
    rw [← hv j (hs hj) hm',l.value f hj,f.scale_phase hs hj hm']
    unfold value
    rw [hw j hj]
    ring
  refine ⟨r,E,l,hE,W,value i,hu,fun e => hc' ?_,fun j hj hm' => ?_⟩
  · rw [← hval i hi hm,e,mul_zero]
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero (size t m) f.ne))
    ((hval j hj hm').trans (hval i hi hm).symm)

end J2.Twenty345
