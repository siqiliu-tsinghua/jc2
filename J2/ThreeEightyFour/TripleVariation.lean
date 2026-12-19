module

public import J2.Poles.TripleLaw
public import J2.TwoForty.Triple.Rows

/-! # First variation at a triple pole in the 5/4 chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial Residue Poles TwoForty.First

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q E F : Plane K} {J u v b : K}

omit [IsAlgClosed K] in
theorem distinct_shift (hu : u ≠ 0) (hv : v ≠ 0)
    (hq : 2*b^2-12*b*v^2*u+15*v^4*u^2 = 0) :
    2*b-5*u*v^2 ≠ 0 := by
  intro he
  apply mul_ne_zero (pow_ne_zero 4 hv) (pow_ne_zero 2 hu)
  linear_combination (2*b-7*u*v^2)*he/5 - 2*hq/5

def first (u v b : K) := term 9 (u^3)+term 5 (3*v*u^2)+term 1 b

def second (u v b : K) :=
  term 12 (u^4)+term 8 (4*v*u^3)+term 4 (4/3*b*u+2*v^2*u^2)+term 0 (4/3*v*(b-v^2*u))

structure Corner (J u v b : K) : Prop where
  unit : u ≠ 0
  jn : J ≠ 0
  quad : 2*b^2-12*b*v^2*u+15*v^4*u^2 = 0
  source : J = -(4/3)*v*b*(b-v^2*u)

omit [IsAlgClosed K] [CharZero K] in
theorem Corner.ne (h : Corner J u v b) : v ≠ 0 ∧ b-v^2*u ≠ 0 := by
  have hn := h.jn
  rw [h.source] at hn
  exact ⟨fun hz => hn (by simp [hz]),fun hz => hn (by rw [hz,mul_zero])⟩

set_option maxHeartbeats 1800000 in
omit [IsAlgClosed K] in
theorem Corner.vanish {a2 a6 b1 b5 b9 : K} (h : Corner J u v b)
    (hj : variation 1 (first u v b) (second u v b) (e1 a2 a6) (f1 b1 b5 b9) = 0)
    (hc : 3*b9 = 4*a6*u) : e1 a2 a6 = 0 ∧ f1 b1 b5 b9 = 0 := by
  have h1 := congrArg (fun f : Polynomial K => f.coeff 1) hj
  have h5 := congrArg (fun f : Polynomial K => f.coeff 5) hj
  have h9 := congrArg (fun f : Polynomial K => f.coeff 9) hj
  have h13 := congrArg (fun f : Polynomial K => f.coeff 13) hj
  simp only [variation,first,second,e1,f1,derivative_add,term_deriv,mul_add,add_mul,
    term_mul,term_scale,coeff_sub,coeff_add,term_coeff,coeff_zero] at h1 h5 h9 h13
  norm_num at h1 h5 h9 h13
  have hu := h.unit
  obtain ⟨hv,hw⟩ := h.ne
  have ha : a2 = 0 := by
    exact h1.resolve_right fun hz => hz.elim hv hw
  subst a2
  have hb : 3*b5 = 4*a6*v := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hu)
    linear_combination -h13/4+3*v*u^2*hc
  have hn : 9*b1*u^2 = 4*a6*(b-3*u*v^2) := by
    apply mul_right_cancel₀ hu
    linear_combination -3*h9/8+3*b*hc
  have ht : a6 = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero hv (distinct_shift hu hv h.quad))
    linear_combination -(h5-4*b*hb+4*v*hn)/16
  subst a6
  have hq : b9 = 0 := by linear_combination hc/3
  have hp : b5 = 0 := by linear_combination hb/3
  have hs : b1 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    linear_combination hn/9
  simp [e1,f1,term,hq,hp,hs]

open Cluster

omit [IsAlgClosed K] [CharZero K] in
theorem shifted_slot {m j : ℕ} (h : Bound (inward 5 4) P (-((5:ℤ)*m)))
    (hn : (coeffX (focus 5 4 m P) 1).coeff j ≠ 0) :
    ∃ k : ℕ, 4*k + 5*j = 5*m+1 := by
  rw [coeffX_coeff] at hn
  unfold focus at hn
  obtain ⟨n,hn',he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
  have hx := congrArg (· (0 : Fin 2)) he
  have hy := congrArg (· (1 : Fin 2)) he
  simp only [idx_left,idx_right,wt_inward] at hx hy
  have hw := h n hn'
  rw [wt_inward] at hw
  exact ⟨n 0,by omega⟩

omit [IsAlgClosed K] [CharZero K] in
theorem e1_shape (h : Bound (inward 5 4) P (-45)) :
    ∃ a2 a6, coeffX (focus 5 4 9 P) 1 = e1 a2 a6 := by
  refine ⟨((coeffX (focus 5 4 9 P) 1).coeff 2),((coeffX (focus 5 4 9 P) 1).coeff 6),?_⟩
  ext j
  simp only [e1,coeff_add,term_coeff]
  by_cases h2 : j = 2
  · simp [h2]
  by_cases h6 : j = 6
  · simp [h6]
  simp only [ite_eq_right h2,ite_eq_right h6,add_zero]
  by_contra hn
  have hh := shifted_slot (m := 9) h hn
  omega

omit [IsAlgClosed K] [CharZero K] in
theorem f1_shape (h : Bound (inward 5 4) P (-60)) :
    ∃ b1 b5 b9, coeffX (focus 5 4 12 P) 1 = f1 b1 b5 b9 := by
  refine ⟨((coeffX (focus 5 4 12 P) 1).coeff 1),((coeffX (focus 5 4 12 P) 1).coeff 5),((coeffX (focus 5 4 12 P) 1).coeff 9),?_⟩
  ext j
  simp only [f1,coeff_add,term_coeff]
  by_cases h1 : j = 1
  · simp [h1]
  by_cases h5 : j = 5
  · simp [h5]
  by_cases h9 : j = 9
  · simp [h9]
  simp only [ite_eq_right h1,ite_eq_right h5,ite_eq_right h9,add_zero]
  by_contra hn
  have hh := shifted_slot (m := 12) h hn
  omega

omit [IsAlgClosed K] [CharZero K] in
theorem first_row (h : localJac 3 4 E F = MvPolynomial.C J) :
    variation 1 (border E) (border F) (coeffX E 1) (coeffX F 1) = 0 := by
  have ht : coeffX (localJac 3 4 E F) 1 = 0 := by
    rw [h,show MvPolynomial.C J = x K^0*vertical (C J) by simp,
      coeffX_x_vertical,ite_eq_right (by decide)]
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_radial,coeffX_dy] at ht
  norm_num [variation,map_ofNat] at ht ⊢
  linear_combination ht

omit [IsAlgClosed K] [CharZero K] in
theorem cancel_row (hp : Bound (inward 5 4) P (-45)) (hq : Bound (inward 5 4) Q (-60))
    (hc : x K^5 ∣ Q^3-P^4) :
    (coeffX ((focus 5 4 12 Q)^3-(focus 5 4 9 P)^4) 1).coeff 33 = 0 := by
  have hv : zoom 5 4 (Q^3-P^4) = x K^180*((focus 5 4 12 Q)^3-(focus 5 4 9 P)^4) := by
    rw [map_sub,map_pow,map_pow,zoom_eq (m := 60) (a := 5) (b := 4) hq,
      zoom_eq (m := 45) (a := 5) (b := 4) hp]
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_sub]
    rfl
  have he := entry_zoom 5 (by decide : 0 < 4) (Q^3-P^4) 4 33
  rw [hv,← coeffX_coeff,show 4*4+5*33 = 180+1 by decide,coeffX_pad,
    ← coeffX_coeff,coeffX_vanish hc (by decide),coeff_zero] at he
  exact he

omit [IsAlgClosed K] [CharZero K] in
theorem power_variation (E : Plane K) (n : ℕ) :
    coeffX (E^(n+1)) 1 = C ((n:K)+1)*(border E^n*coeffX E 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ E (n+1),coeffX_mul]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,tsub_zero,
      tsub_self,coeffX_zero,map_pow,ih,Nat.cast_add,Nat.cast_one,map_add,map_one]
    ring

structure Face (E F : Plane K) (J u v b : K) : Prop extends Corner J u v b where
  one : border E = first u v b
  two : border F = second u v b

omit [IsAlgClosed K] [CharZero K] in
theorem Face.left (h : Face E F J u v b) :
    (border E).natDegree ≤ 9 ∧ (border E).coeff 9 = u^3 := by
  rw [h.one,first]
  constructor
  · exact natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (term_deg ..) ((term_deg ..).trans (by decide)))
      ((term_deg ..).trans (by decide))
  · norm_num [term_coeff]

omit [IsAlgClosed K] [CharZero K] in
theorem Face.right (h : Face E F J u v b) :
    (border F).natDegree ≤ 12 ∧ (border F).coeff 12 = u^4 := by
  rw [h.two,second]
  constructor
  · exact natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (term_deg ..) ((term_deg ..).trans (by decide)))
        ((term_deg ..).trans (by decide))) ((term_deg ..).trans (by decide))
  · norm_num [term_coeff]

omit [IsAlgClosed K] [CharZero K] in
theorem Face.cancel {a2 a6 b1 b5 b9 : K} (h : Face E F J u v b)
    (he : coeffX E 1 = e1 a2 a6) (hf : coeffX F 1 = f1 b1 b5 b9)
    (hc : (coeffX (F^3-E^4) 1).coeff 33 = 0) : 3*b9 = 4*a6*u := by
  have ha : (coeffX E 1).natDegree ≤ 6 := by
    rw [he,e1]
    exact natDegree_add_le_of_degree_le ((term_deg ..).trans (by decide)) (term_deg ..)
  have hb : (coeffX F 1).natDegree ≤ 9 := by
    rw [hf,f1]
    exact natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ((term_deg ..).trans (by decide))
        ((term_deg ..).trans (by decide))) (term_deg ..)
  rw [coeffX_sub,power_variation F 2,power_variation E 3,coeff_sub,coeff_C_mul,
    coeff_C_mul,coeff_mul_add_eq_of_natDegree_le (df := 2*12) _ hb,
    coeff_mul_add_eq_of_natDegree_le (df := 3*9) _ ha,coeff_pow_of_natDegree_le h.left.1,
    coeff_pow_of_natDegree_le h.right.1,h.left.2,h.right.2,he,hf] at hc
  · norm_num [e1,f1,term_coeff] at hc
    apply mul_right_cancel₀ (pow_ne_zero 8 h.unit)
    linear_combination hc
  · rw [natDegree_pow]
    nlinarith [h.left.1]
  · rw [natDegree_pow]
    nlinarith [h.right.1]

omit [IsAlgClosed K] in
theorem Face.flat (hp : Bound (inward 5 4) P (-45)) (hq : Bound (inward 5 4) Q (-60))
    (hc : x K^5 ∣ Q^3-P^4) (h : Face (focus 5 4 9 P) (focus 5 4 12 Q) J u v b)
    (hj : localJac 3 4 (focus 5 4 9 P) (focus 5 4 12 Q) = MvPolynomial.C (4*J)) :
    coeffX (focus 5 4 9 P) 1 = 0 ∧ coeffX (focus 5 4 12 Q) 1 = 0 := by
  obtain ⟨a2,a6,he⟩ := e1_shape hp
  obtain ⟨b1,b5,b9,hf⟩ := f1_shape hq
  have hw := first_row hj
  rw [h.one,h.two,he,hf] at hw
  rw [he,hf]
  exact h.toCorner.vanish hw (h.cancel he hf (cancel_row hp hq hc))

end J2.ThreeEightyFour.TripleColumn
