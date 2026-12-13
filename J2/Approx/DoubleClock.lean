module

public import J2.GD.Orders
public import J2.Univariate.Change

/-!
# A common cubic amplitude at all double roots

When f has only simple and double roots, the first error g in a
square approximation has to vanish at all of them. If the double-root
amplitudes agree, g³/f is a scalar multiple of the positive clock
modulo f, but has a multiple zero at every simple root.
-/

@[expose] public section
noncomputable section
namespace J2.Approx
open Polynomial

variable {K : Type*} [Field K] {f g p H S : Polynomial K} {z t C₀ : K} {c D : ℕ}

theorem derivative_simple_factor (he : f = (X-C z)*p) :
    (derivative f).eval z = p.eval z := by
  rw [he,derivative_mul,derivative_X_sub_C]
  simp

theorem simple_error (hf : f ≠ 0) (he : g^2 = f*H) (hz : f.rootMultiplicity z = 1)
    (hg : g.IsRoot z) : H.eval z = 0 := by
  obtain ⟨p,hp,hn⟩ := order_factor hf z
  rw [hz,pow_one] at hp
  have hl := congrArg (eval z) (congrArg derivative he)
  rw [sq,derivative_mul,derivative_mul,eval_add,eval_add,eval_mul,eval_mul,eval_mul,eval_mul,
    hg.eq_zero,derivative_simple_factor hp,((rootMultiplicity_pos hf).mp (by omega :
      0 < f.rootMultiplicity z)).eq_zero] at hl
  simpa [hn] using hl.symm

theorem double_error (he : g^2 = f*H) (hf : f = (X-C z)^2*p) (hp : p.eval z ≠ 0)
    (hg : g.IsRoot z) (h : (derivative g).eval z ^ 3 = C₀*p.eval z) :
    (derivative g).eval z*H.eval z = C₀ := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hg
  rw [hq,mul_pow,hf,mul_assoc] at he
  have hh := congrArg (eval z) (mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero z)) he)
  rw [eval_pow,eval_mul] at hh
  rw [derivative_simple_factor hq] at h ⊢
  apply mul_right_cancel₀ hp
  linear_combination h - q.eval z*hh

variable [CharZero K] [IsAlgClosed K]

theorem double_clock (h : Clock c D f S 1) (hd : f.natDegree = D) (hc : c < D)
    (ht : f.rootMultiplicity t = 1) (hm : ∀ z : K, f.rootMultiplicity z ≤ 2)
    (hg : g ≠ 0) (hl : 3*g.natDegree ≤ c+D) (hz : ∀ z : K, f.IsRoot z → g.IsRoot z)
    (hk : C₀ ≠ 0) (hn : (c:K)*2-D ≠ 0)
    (he : ∀ (z : K) (p : Polynomial K), f.rootMultiplicity z = 2 →
      f = (X-C z)^2*p → p.eval z ≠ 0 → (derivative g).eval z ^ 3 = C₀*p.eval z) :
    False := by
  have hdiv : f ∣ g^2 := by
    apply GD.dvd_of_orders h.nz
    intro z
    rw [order_pow hg]
    by_cases hr : f.IsRoot z
    · have := (rootMultiplicity_pos hg).mpr (hz z hr)
      have := hm z
      omega
    rw [rootMultiplicity_eq_zero hr]; omega
  obtain ⟨H,hH⟩ := hdiv
  have hh : H ≠ 0 := fun h => pow_ne_zero 2 hg (by rw [hH,h,mul_zero])
  let b := ((c:K)*2-D)*C₀
  let W := C b*S-g*H
  have root (z : K) (hr : f.IsRoot z) : W.IsRoot z := by
    simp [W,IsRoot,(h.at_root hr).1.eq_zero,(hz z hr).eq_zero]
  have hw : W ≠ 0 := by
    have hr := (rootMultiplicity_pos h.nz).mp (show 0 < f.rootMultiplicity t by omega)
    have hs := right_ne_zero_of_mul ((h.at_root hr).2.trans_ne one_ne_zero)
    intro hx
    have hv := congrArg (eval t) (congrArg derivative hx)
    simp [W,(hz t hr).eq_zero,simple_error h.nz hH ht (hz t hr),hs,b,hn,hk] at hv
  have hdv : f ∣ W := by
    apply GD.dvd_of_orders h.nz
    intro z
    have hm' := hm z
    by_cases hn' : 0 < f.rootMultiplicity z
    · have hr := (rootMultiplicity_pos h.nz).mp hn'
      have hw' := (rootMultiplicity_pos hw).mpr (root z hr)
      by_cases ht' : f.rootMultiplicity z = 2
      · obtain ⟨p,hp,hp'⟩ := order_factor h.nz z
        rw [ht'] at hp
        have hh' := double_error hH hp hp' (hz z hr) (he z p ht' hp hp')
        have ht'' := (h.at_root hr).2
        rw [ht',Nat.cast_ofNat] at ht''
        rw [ht']
        apply lt_rootMultiplicity_of_isRoot_iterate_derivative hw
        intro m hm
        interval_cases m
        · exact root z hr
        change (derivative W).eval z = 0
        rw [show W = _ from rfl,map_sub,derivative_C_mul,derivative_mul,eval_sub,eval_mul,eval_C,
          eval_add,eval_mul,eval_mul,(hz z hr).eq_zero,hh']
        unfold b
        linear_combination C₀*ht''
      omega
    omega
  have h₁ : S.natDegree ≤ c := by
    by_cases hu : 1 < S.natDegree
    · have ht' := h.degree (h.den.trans_eq hd.symm) hu
      rw [hd,mul_comm c] at ht'
      exact (Nat.mul_left_cancel h.den ht').symm.le
    have := h.pos
    omega
  have h₂ := congrArg natDegree hH
  rw [natDegree_pow,natDegree_mul h.nz hh,hd] at h₂
  have h₃ : W.natDegree ≤ c := (natDegree_sub_le ..).trans
    (max_le ((natDegree_C_mul_le ..).trans h₁) (natDegree_mul_le.trans (by omega)))
  have := natDegree_le_of_dvd hdv hw
  omega

end J2.Approx
