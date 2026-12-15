module

public import J2.Approx.Compare
public import J2.Residue.CarryPowers

/-! # Transport of a missing corner through a weighted split -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P S T W R : Plane K} {m n q a b l i j M : ℕ}

theorem Bound.focus_zero (h : Bound (inward a b) P (-((a:ℤ)*m)))
    (hd : x K^q ∣ P) (ht : a*m+i < b*q+a*j) : entry (focus a b m P) i j = 0 := by
  by_contra hn
  unfold focus at hn
  obtain ⟨d,hd',he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
  have hw := h d hd'
  have hq := Nat.mul_le_mul_left b (x_order_le hd hd')
  rw [idx_eq_iff,wt_inward,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul] at he
  rw [wt_inward,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul] at hw
  rw [he.2] at ht
  omega

theorem Bound.focus_read (h : Bound (inward a b) P (-((a:ℤ)*m))) (hb : 0 < b)
    (he : a*m+i = b*q+a*j) : entry (focus a b m P) i j = entry P q j := by
  have hu := entry_zoom a hb P q j
  rw [← he,add_comm,zoom_eq (m := a*m) (by rw [Nat.cast_mul]; exact h),entry_pad,
    Nat.cast_mul] at hu
  exact hu

theorem Bound.focus_power (h : Bound (inward a b) P (-((a:ℤ)*m))) (n : ℕ) :
    focus a b (n*m) (P^n) = focus a b m P ^ n := by
  rw [focus,focus,show -((a:ℤ)*↑(n*m:ℕ)) = n*(-((a:ℤ)*m)) by push_cast; ring,h.reindex_pow]

namespace Approx

/-- Lift the missing corner together with an exact representative of the error.
The new root has the same border as the original root at the split. -/
theorem trim [CharZero K] [IsAlgClosed K]
    (hn : 1 < n) (hm : 0 < m) (hl : 0 < l) (hb : 0 < b)
    (hp : Starts P (n*m)) (hw : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ))))
    (hq : a*m+l ≤ b*q) (hd : x K^q ∣ P-S^n)
    (hj : b*i = a*m+l)
    (hs : entry S i 0 = 0)
    (hr : (border R).natDegree = m)
    (he : focus a b (n*m) P-R^n = x K^l*W)
    (hM : a*(n*m)+l < b*q+a*(M+1)) :
    ∃ V Z U, V-R = x K^l*U ∧ border V = border R ∧ entry V l 0 = 0 ∧
      focus a b (n*m) P-V^n = x K^l*Z ∧ (border Z).natDegree ≤ M := by
  have hq' : 0 < q := Nat.pos_of_mul_pos_left (by omega : 0 < b*q)
  have hv := (starts_pow hp hd.choose_spec hq' hn.le).power_bound hp hm hn hw hd (by omega) hq'
  let T := focus a b m S
  have ht : entry T l 0 = 0 := (hv.focus_read hb (by rw [hj,mul_zero,add_zero])).trans hs
  have hg (u j : ℕ) (hj : a*(n*m)+u < b*q+a*j) :
      entry (focus a b (n*m) P-T^n) u j = 0 := by
    have h := (hw.sub (hv.inward_power n)).focus_zero hd hj
    rw [focus,map_sub] at h
    change entry (focus a b (n*m) P-focus a b (n*m) (S^n)) u j = 0 at h
    rw [hv.focus_power] at h
    exact h
  have hh (u : ℕ) (hu : u < l) (j : ℕ) (hj : (n-1)*m ≤ j) :
      entry (R^n-T^n) u j = 0 := by
    have hv' := Nat.mul_le_mul_left a hj
    rw [show R^n-T^n = focus a b (n*m) P-T^n-(focus a b (n*m) P-R^n) by ring,
      entry_sub,he,entry_x_pow_mul hu,sub_zero]
    apply hg
    rw [show n*m = (n-1)*m+m by rw [← Nat.succ_mul,show (n-1).succ = n by omega],mul_add]
    omega
  obtain ⟨c,hc,hv'⟩ := compare_rows hn hl hm hr hh
  let V := MvPolynomial.C c*T
  obtain ⟨U,hU⟩ := dvd_neg.mpr hv'
  rw [neg_sub] at hU
  change V-R = _ at hU
  have ha := congrArg border hU
  rw [map_sub,map_mul _ (x K^l),map_pow,border_x,zero_pow hl.ne',zero_mul,sub_eq_zero] at ha
  have hz : entry V l 0 = 0 := by
    rw [show V = _ from rfl,← slice_coeff,slice_scale,coeff_C_mul,slice_coeff,ht,mul_zero]
  obtain ⟨Z,hZ,_⟩ := correction R U hl n
  have hv'' : V^n = T^n := by rw [show V = _ from rfl,mul_pow,← map_pow,hc,map_one,one_mul]
  have he' : focus a b (n*m) P-V^n = x K^l*(W-Z) := by
    rw [show V = R+x K^l*U by rw [← hU]; ring,hZ,mul_sub,← he]
    ring
  refine ⟨V,W-Z,U,hU,ha,hz,he',?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← entry_row _ l,← he',hv'']
  exact hg _ _ (hM.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left a hj) _))

/-- An omitted horizontal corner descends to a divisibility constraint on
the first error at a split. All high coefficients of the error agree with
the linearized power times a polynomial vanishing at zero. -/
theorem window [CharZero K] [IsAlgClosed K]
    (hn : 1 < n) (hm : 0 < m) (hl : 0 < l) (hb : 0 < b)
    (hp : Starts P (n*m)) (hw : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ))))
    (hq : a*m+l ≤ b*q) (hd : x K^q ∣ P-S^n)
    (hj : b*i = a*m+l)
    (hs : entry S i 0 = 0)
    (hr : (border R).natDegree = m) (hr' : entry R l 0 = 0)
    (he : focus a b (n*m) P-R^n = x K^l*W)
    (hM : a*(n*m)+l < b*q+a*(M+1)) :
    ∃ Z : K[X], Z.eval 0 = 0 ∧ (border W-(border R)^(n-1)*Z).natDegree ≤ M := by
  obtain ⟨V,L,U,hU,_,ht,he',hd'⟩ := trim hn hm hl hb hp hw hq hd hj hs hr he hM
  have hu : (border U).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,← entry_row U l,← hU,entry_sub,hr',sub_zero]
    exact ht
  obtain ⟨Z,hZ,hz⟩ := correction R U hl n
  have hl' : L = W-Z := by
    apply mul_left_cancel₀ (pow_ne_zero l (MvPolynomial.X_ne_zero (R := K) (0:Fin 2)))
    rw [← he',show V = R+x K^l*U by rw [← hU]; ring,hZ,mul_sub,← he]
    ring
  refine ⟨n*border U,by rw [eval_mul,hu,mul_zero],?_⟩
  rw [show border W-(border R)^(n-1)*(n*border U) = border L by rw [hl',map_sub,hz]; ring]
  exact hd'

end Approx

/-- A lifted power beyond a split forces vanishing at the parent centre.
No degree bound on the lifted polynomial is needed. -/
theorem PowerRow.order_of_lift [CharZero K] [IsAlgClosed K] {f : K[X]}
    (h : PowerRow n P q f) (hn : 1 < n) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hp : Starts P (n*m))
    (hw : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ))))
    (hr : (border R).natDegree = m)
    (hd : x K^l ∣ focus a b (n*m) P-R^n)
    (hq : b*q ≤ a*m+l) : (n-1)*m ≤ f.natTrailingDegree := by
  by_contra! hlt
  have hh := Nat.mul_lt_mul_of_pos_left hlt ha
  have he : a*(n*m) = a*((n-1)*m)+a*m := by
    rw [← mul_add,← Nat.succ_mul,show (n-1).succ = n by omega]
  have ht := (h.initial_order hn hm hp hw hb).resolve_left (Nat.not_le.mpr hlt)
  have hv := congrArg border hd.choose_spec
  rw [map_sub,map_pow,map_mul,map_pow,border_x,zero_pow hl.ne',zero_mul,sub_eq_zero] at hv
  obtain ⟨u,L,hu,h₁,h₂⟩ := h.descend hn hm hp hw hb (by omega) hr hv
  have hi := hu.degree_of_lift hn hm hr hd (by omega)
  have := Nat.mul_le_mul_left a hi
  omega

end J2
