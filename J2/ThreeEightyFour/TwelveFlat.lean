module

public import J2.ThreeEightyFour.TwelveFlow
public import J2.ThreeEightyFour.TwelveAngles
import J2.GD.Flux.Transport
import J2.Approx.DoubleTerm
import J2.Poles.Forced

/-! # Vanishing at the single and triple roots before the first displacement -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

omit [IsAlgClosed K] [CharZero K] in
theorem order_of_center (h : ∀ j < i, entry (center z P) n j = 0) :
    (X-C z)^i ∣ coeffX P n := by
  obtain ⟨R,hr⟩ := X_pow_dvd_iff.mpr
    (show ∀ j < i, (coeffX (center z P) n).coeff j = 0 from
      fun j hj => by rw [coeffX_coeff,h j hj])
  rw [coeffX_center] at hr
  refine ⟨R.comp (X-C z),?_⟩
  have hh := congrArg (fun R : K[X] => R.comp (X-C z)) hr
  rw [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp,X_comp] at hh
  exact hh

omit [IsAlgClosed K] [CharZero K] in
theorem under {a b k : ℕ} (hp : Bound (inward a b) P (-((a:ℤ)*k)))
    (he : b*i+a*j < a*k) : entry P i j = 0 := by
  by_contra hn
  have hh := hp (idx i j) (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,
    ← Nat.cast_mul] at hh
  omega

omit [IsAlgClosed K] in
theorem shifted_simple {a : ℕ} (t : Tie P Q 2 3 1 a 1)
    (s : Split P Q H 2 3 1 a 1) (hz : (col H).rootMultiplicity z = 1) :
    coeffX P a ≠ 0 := by
  obtain ⟨α,_,ha,_,he,_⟩ := s.powers
  obtain ⟨β,hb,hg⟩ := full_multiplicity (s.col_ne t.bp) (s.degree t.bp) hz
  have hn := coeff_second_power (s.nonzero_center t.bp hz) (by decide : 0 < 2)
    (mul_ne_zero ha (pow_ne_zero 2 hb))
  have hv : initialCol P a 1 2 = C (α*β^2)*(X-C z)^2 := by
    rw [initialCol,t.first.border_reindex]
    change col (front P (2*1) a 1) = _
    rw [he,map_mul,col_C,map_pow,hg,pow_one,mul_pow,← map_pow,← mul_assoc,← map_mul]
  rw [← hv,t.first.initial_entry t.bp (i := a) (by omega),← coeffX_coeff] at hn
  exact fun h => hn (by rw [h,coeff_zero])

omit [IsAlgClosed K] in
private theorem before_shift (p : Shifts 2 3 6 1 P Q U V) :
    U = P ∧ V = Q ∨ ∃ a : ℕ, 0 < a ∧ Tie P Q 2 3 1 a 1 ∧ coeffX P a ≠ 0 := by
  induction p with
  | refl => exact .inl ⟨rfl,rfl⟩
  | push _ t _ s hz ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|h
    · exact ⟨_,t.ap,t,shifted_simple t s hz⟩
    exact h

theorem Column.simple (h : Column P Q f J) (hz : f.rootMultiplicity z = 1)
    (hn : n = 1 ∨ n = 3) (ho : OddGap P n) : X-C z ∣ coeffX P n := by
  obtain ⟨U,V,p,_,t⟩ := (h.toFace.chart hz (by decide)).forced (a := 7) (b := 2)
    (by decide +kernel) (by decide) rfl
  rw [← pow_one (X-C z)]
  apply order_of_center
  intro j hj
  have hj : j = 0 := by omega
  subst j
  rcases before_shift p with ⟨rfl,rfl⟩|⟨a,ha,t',hh⟩
  · exact under t.first (by omega)
  by_cases ha' : a = 1 ∧ n = 3
  · obtain ⟨rfl,rfl⟩ := ha'
    exact absurd (by rw [coeffX_center,ho 1 (by decide) rfl,zero_comp]) hh
  exact under t'.first (by simp; omega)

omit [IsAlgClosed K] [CharZero K] in
theorem Attached.bound (h : Attached P Q) (n : ℕ) : (coeffX P n).natDegree ≤ 24+n := by
  obtain ⟨U,V,f,J,z,a,b,_,_,_,_,_,t,ha,_,rfl,rfl⟩ := h.parent
  have hv := zoom_degree (center z U) (24+n)
  have hh : zoom 1 1 (center z U) = x K^24 * focus 1 1 24 (center z U) := zoom_eq t.first
  rw [hh,coeffX_pad] at hv
  rwa [coeffX_scale,natDegree_C_mul ha]

theorem Column.flat (h : Column P Q f J) (hn : n = 1 ∨ n = 3) (ho : OddGap P n)
    (ht : ∀ z ∈ group f 3, (X-C z)^5 ∣ coeffX P n) : Flat f (coeffX P n) := by
  intro z
  by_cases hz : f.rootMultiplicity z = 3
  · rw [hz]
    exact ht z ((mem_group (by decide : 0 < 3)).mpr hz)
  have hm := h.orders z hz
  by_cases he : f.rootMultiplicity z = 0
  · simp [he]
  have hl : f.rootMultiplicity z = 1 := by omega
  rw [hl,show 2*1-1 = 1 by decide,pow_one]
  exact h.simple hl hn ho

theorem Column.first_flow (h : Column P Q f J) (a : Attached P Q) :
    2*coeffX Q 1 = 3*f*coeffX P 1 ∧
    ∃ R : K[X], R.natDegree ≤ 2 ∧ Flow 1 f (coeffX P 1) R := by
  have hp : OddGap P 1 := by intro i hi hi'; omega
  have hq : OddGap Q 1 := by intro i hi hi'; omega
  have hm : Flat f (coeffX P 1) := by
    apply h.flat (.inl rfl) hp
    intro z hz
    apply order_of_center
    intro j hj
    exact under (h.angle hz).1.first (by omega)
  obtain ⟨ht,R,hd,hr⟩ := reduce h (a.lift h) hp hq rfl (by decide) (a.bound 1) hm
  have := hr.degree h.degree (a.bound 1)
  exact ⟨ht,R,by omega,hr⟩

variable {R D : K[X]}

omit [IsAlgClosed K] in
theorem Flow.value (h : Flow 1 f D R) (hf : f ≠ 0) (hz : f.rootMultiplicity z = 3)
    (hd : (X-C z)^6 ∣ D) : R.eval z = 0 := by
  obtain ⟨A,ha,ha'⟩ := order_factor hf z
  rw [hz] at ha
  obtain ⟨T,rfl⟩ := hd
  unfold Flow at h
  rw [ha,derivative_mul,derivative_pow,derivative_X_sub_C] at h
  norm_num [map_ofNat] at h
  have he : 30*A^2*R = (X-C z)*(5*T-10*A*derivative A*R+8*A^2*derivative R) := by
    apply mul_left_cancel₀ (pow_ne_zero 5 (X_sub_C_ne_zero z))
    linear_combination -h
  have hh := congrArg (eval z) he
  simp only [eval_mul,eval_ofNat,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ha'))

theorem Column.no_first (h : Column P Q f J) (a : Attached P Q)
    (hn : (group f 3).card = 3) : coeffX P 1 = 0 ∧ coeffX Q 1 = 0 := by
  classical
  obtain ⟨ht,R,hd,hr⟩ := h.first_flow a
  have hp : R = 0 := by
    by_contra hn'
    have hs : group f 3 ⊆ R.roots.toFinset := by
      intro z hz
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hn').mpr
      apply hr.value h.monic.ne_zero ((mem_group (by decide : 0 < 3)).mp hz)
      apply order_of_center
      intro j hj
      have hh := (h.angle hz).1.first
      by_cases he : j = 5
      · subst j
        rw [← hh.initial_entry (by decide) (by decide)]
        exact (h.even hn.le hz).first _ (by decide) (by decide)
      exact under hh (by omega)
    have hh := (Finset.card_le_card hs).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' R))
    omega
  unfold Flow at hr
  rw [hp,derivative_zero,mul_zero,mul_zero,sub_zero] at hr
  have hu := (mul_eq_zero.mp hr).resolve_left (by norm_num)
  rw [hu,mul_zero] at ht
  exact ⟨hu,(mul_eq_zero.mp ht).resolve_left (by norm_num)⟩

end J2.ThreeEightyFour.Twelve
