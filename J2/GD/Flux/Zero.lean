module

public import J2.GD.Flux.Transport
public import J2.GD.Unit

/-!
# The zero area exponent

For c < 0 the coefficient at degree E+F is constant. Descending along
any local root shows that its value is zero. For c = 0 the coefficient
is affine with nonzero derivative and must vanish at every point of the
border, which therefore has just one distinct root.
-/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K]
  {E F k : ℕ} {P Q : Plane K} {c : ℤ} {J : K}

theorem flux_regular (hp : 0 < (border P).natDegree) (h : x K^F ∣ localJac 0 F P Q) :
    fluxRow 0 F P Q = 0 := by
  have hd := numerator hp h
  rw [fluxRow,zero_add,coeffX_mul]
  apply Finset.sum_eq_zero
  intro l _
  rw [coeffX_radial]
  by_cases hl : l = 0
  · rw [hl,Nat.sub_zero,Int.cast_natCast,sub_self,zero_mul,mul_zero]
  · by_cases hf : F = 0
    · simp [hf]
    rw [coeffX_vanish hd (by omega),mul_zero,mul_zero]

theorem flux_constant (h : x K^(E+F+1) ∣ localJac E F P Q) (z : K) :
    (fluxRow E F P Q).eval z = (fluxRow E F P Q).eval 0 := by
  have hd := flux_derivative E F P Q
  rw [coeffX_vanish h (by omega),neg_zero] at hd
  rw [eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hd)]
  simp

variable [IsAlgClosed K]

set_option maxHeartbeats 550000 in
theorem flux_at_zero (hp : Starts P k) (hk : 0 < k)
    (h : x K^(E+F) ∣ localJac E F P Q) :
    (fluxRow E F P Q).eval 0 = 0 := by
  induction k using Nat.strong_induction_on generalizing P Q E F with
  | h k ik =>
    induction E using Nat.strong_induction_on generalizing P Q F with
    | h E ie =>
      by_cases hn : E = 0
      · subst E
        rw [Nat.cast_zero,zero_add] at h
        rw [flux_regular (hk.trans_le (hp.ord ▸ natTrailingDegree_le_natDegree _)) h,eval_zero]
      obtain ⟨a,b,ha,hb,hle,hw,ht⟩ := slope hp hk (Nat.pos_of_ne_zero hn)
      let U := reindex (inward a b) (-((a:ℤ)*k)) 1 P
      let V := zoom a b Q
      have hd : (border U).natDegree = k := by
        have hh := hp.front_height ha b
        have he := profile_top (homogeneous_face _ _ _)
          (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; omega) hh.nonzero
        rw [show U = _ from rfl,hw.border_reindex]
        exact Nat.cast_injective (R := ℤ) (he.unique hh)
      have hu : border U ≠ 0 := fun hz => hk.ne (by rw [← hd,hz,natDegree_zero])
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (border U)
        (degree_ne_of_natDegree_ne (n := 0) (by omega))
      let l := (border U).rootMultiplicity z
      have hl : 0 < l := (rootMultiplicity_pos hu).mpr hz
      have hkl : l ≤ k := (order_le_degree (border U) z).trans_eq hd
      have hs : Starts (center z U) l := by
        constructor <;> rw [border_center]
        · exact mt comp_X_add_C_eq_zero_iff.mp hu
        · exact (rootMultiplicity_eq_natTrailingDegree ..).symm
      obtain ⟨W,hW⟩ := h
      have he : a+b*(E+F)-a*k = (b*E-a*k)+(b*F)+a := by
        rw [Nat.mul_add]; omega
      have hj : x K^((b*E-a*k)+b*F+1) ∣ localJac (↑(b*E-a*k:ℕ)) (↑(b*F:ℕ)) U V := by
        have hh := unit_zoom hw hle (by rw [Nat.mul_add]; omega) hW
        rw [he] at hh
        exact (pow_dvd_pow _ (by omega : b*E-a*k+b*F+1 ≤ b*E-a*k+b*F+a)).trans ⟨_,hh⟩
      have hh' := center_dvd ((pow_dvd_pow _ (Nat.le_succ _)).trans hj) z
      have hz' : (fluxRow (b*E-a*k) (b*F) (center z U) (center z V)).eval 0 = 0 := by
        rcases hkl.eq_or_lt with he|hlt
        · rw [he] at hs
          have ht' : b*E-a*k < E := by
            rcases hle.eq_or_lt with eq|lt
            · omega
            obtain ⟨hcop,hw'⟩ := ht lt
            have heq := integer_of_full hp hk ha hb hcop hw' hw (z := z) he
            rw [heq,one_mul]
            have := Nat.mul_pos ha hk
            omega
          exact ie _ ht' hs hh'
        · exact ik _ hlt hs hl hh'
      rw [flux_center,eval_comp,eval_add,eval_X,eval_C,zero_add,flux_constant hj] at hz'
      have hh := flux_zoom hw hle hb Q F
      exact (mul_eq_zero.mp (hh.symm.trans hz')).resolve_left (Nat.cast_ne_zero.mpr hb.ne')

/-- The missing case between positive and negative clocks. -/
theorem full_of_unit {W : Plane K} (hp : 0 < (border P).natDegree)
    (h : localJac E F P Q = x K^(E+F)*W) (hw : border W = C J) (hn : J ≠ 0) :
    ∃ z : K, (border P).rootMultiplicity z = (border P).natDegree := by
  classical
  have hs : x K^(E+F) ∣ localJac E F P Q := ⟨W,h⟩
  have hd := flux_derivative E F P Q
  have hh := coeffX_pad W (E+F) 0
  rw [add_zero,coeffX_zero,hw] at hh
  rw [h,hh] at hd
  have hu : derivative (fluxRow E F P Q + C J*X) = 0 := by
    rw [map_add,hd,derivative_C_mul,derivative_X,mul_one,neg_add_cancel]
  have hl := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hu)
  have hb : border P ≠ 0 := fun he => hp.ne (by rw [he,natDegree_zero])
  let d := (fluxRow E F P Q + C J*X).coeff 0
  have he : (border P).roots = Multiset.replicate (border P).natDegree (d/J) := by
    apply Multiset.eq_replicate.mpr
    refine ⟨(IsAlgClosed.splits _).natDegree_eq_card_roots.symm,?_⟩
    intro z hz
    have hk := (rootMultiplicity_pos hb).mpr ((mem_roots hb).mp hz)
    have hc : Starts (center z P) ((border P).rootMultiplicity z) := by
      constructor <;> rw [border_center]
      · exact mt comp_X_add_C_eq_zero_iff.mp hb
      · exact (rootMultiplicity_eq_natTrailingDegree ..).symm
    have hh := flux_at_zero hc hk (center_dvd hs z)
    rw [flux_center,eval_comp,eval_add,eval_X,eval_C,zero_add] at hh
    have hv := congrArg (eval z) hl
    rw [eval_add,hh,zero_add,eval_mul,eval_C,eval_X,eval_C] at hv
    exact (eq_div_iff hn).mpr ((mul_comm z J).trans hv)
  exact ⟨d/J,by rw [← count_roots,he,Multiset.count_replicate_self]⟩

theorem full_at_zero (hp : 0 < (border P).natDegree)
    (h : localJac E F P Q = MvPolynomial.C J*x K^(E+F)) (hn : J ≠ 0) :
    ∃ z : K, (border P).rootMultiplicity z = (border P).natDegree :=
  full_of_unit hp (h.trans (mul_comm _ _)) (border_C J) hn

end J2.GD
