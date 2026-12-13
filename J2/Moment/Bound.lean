module

public import J2.Moment.Clear
public import J2.Residue.Lead

/-! # Newton bounds for polynomial quotients truncated in X -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment

variable {K : Type*} [Field K] {P Q Z : Plane K} {N k : ℕ} {a b : ℤ} {w : Weight}

theorem face_divisible (h : x K^N ∣ P) (w : Weight) (a : ℤ) :
    x K^N ∣ face w a P := by
  apply x_pow_dvd
  intro d hd
  by_contra! hl
  have he := x_dvd_entry h hl (d 1)
  rw [entry,idx_eta] at he
  exact mem_support_iff.mp (mem_face_iff.mp hd).1 he

theorem bound (hp : Bound w P a) (hq : Bound w Q b)
    (he : wt w (idx 0 k) = a) (hn : (border P).coeff k ≠ 0)
    (hz : Bound (axis 0) Z ((N:ℤ)-1)) (hd : x K^N ∣ Q-P*Z) :
    Bound w Z (b-a) := by
  by_cases h₀ : Z = 0
  · exact h₀.symm ▸ bound_zero _ _
  obtain ⟨c,hc⟩ := top_exists w h₀
  apply hc.bound.mono
  by_contra! hh
  have hv := face_divisible hd w (a+c)
  rw [map_sub,hq.face_zero (by omega),zero_sub,dvd_neg,hp.face_mul hc.bound] at hv
  have hpn : border (face w a P) ≠ 0 := by
    intro h
    have hl := border_coeff (face w a P) k
    rw [h,Polynomial.coeff_zero,coeff_face,ite_eq_left he] at hl
    exact hn ((border_coeff P k).trans hl.symm)
  have hu := x_pow_cancel hpn hv
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc.ne
  have hi := hz _ (mem_face_iff.mp hd).1
  rw [wt_axis] at hi
  have hj := x_dvd_entry hu (by omega : d 0 < N) (d 1)
  rw [entry,idx_eta] at hj
  exact mem_support_iff.mp hd hj

open Residue

theorem piece_zero [CharZero K] [IsAlgClosed K] {m e f u v r : ℕ} {c : ℤ}
    (hm : 0 < m) (hh : (border P).rootMultiplicity 0 = k)
    (hu : 0 < u) (hv : 0 < v)
    (hw : Bound (inward u v) P (-((u:ℤ)*k))) (hq : Bound (inward u v) Q (-(r:ℤ)))
    (hs : PowerSource P Q e f c)
    (hl : ∀ i < N, ∀ z : K, z ≠ 0 → 0 < (border P).rootMultiplicity z →
      c*(border P).rootMultiplicity z ≤ e ∧
        ((e:ℤ)+i-f)*(border P).rootMultiplicity z < e)
    (ht : ∀ i < N, v*i+u*(k-1) < r)
    {n i : ℕ} {L B R : Plane K} (h : Piece P (L*Q) B R m n)
    (hi : i < N) (hlong : i+2*e+u*k+r < n) : entry R i (m-1) = 0 := by
  by_contra hn
  obtain ⟨z,l,U,W,lpos,_,hl',hw',he,hn'⟩ := h.pole hm (by omega : i < n) hn
  by_cases hz : z = 0
  · subst z
    rw [hh] at hl'
    subst l
    simp only [center,map_zero,add_zero,subst_id] at hw'
    have hx := hw'.zoom lpos he hu hv hw
      (show u*k+r ≤ v*n from le_trans (by omega) (Nat.le_mul_of_pos_left n hv))
    have hd : x K^r ∣ zoom u v (L*Q) := by
      rw [map_mul,zoom_eq hq]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hd' := hx.cancel (ht i hi) ((pow_dvd_pow _ (ht i hi)).trans hd)
    rw [entry_zoom u hv] at hd'
    exact hn' hd'
  · obtain ⟨A,d,p,hA,hf,hj⟩ := hs
    have hh' : PowerSource P (L*Q) e f c :=
      ⟨A,d,p,dvd_mul_of_dvd_right hA _,hf,hj⟩
    rw [← hl'] at lpos
    obtain ⟨hc,hg⟩ := hl i hi z hz lpos
    rw [hl'] at lpos hc hg
    exact not_le_of_gt hg (hw'.power_weight lpos he (by omega)
      hn' (hh'.centered z) hc)

theorem quiet [CharZero K] [IsAlgClosed K] {m e f u v r : ℕ} {c : ℤ}
    (hp : MonicY P m) (hm : 0 < m) (hh : (border P).rootMultiplicity 0 = k)
    (hu : 0 < u) (hv : 0 < v)
    (hw : Bound (inward u v) P (-((u:ℤ)*k))) (hq : Bound (inward u v) Q (-(r:ℤ)))
    (hs : PowerSource P Q e f c)
    (hl : ∀ i < N, ∀ z : K, z ≠ 0 → 0 < (border P).rootMultiplicity z →
      c*(border P).rootMultiplicity z ≤ e ∧
        ((e:ℤ)+i-f)*(border P).rootMultiplicity z < e)
    (ht : ∀ i < N, v*i+u*(k-1) < r) :
    Quiet P Q m N := by
  intro L T hr i hi
  let n := i+2*e+u*k+r+1
  have h := whole hp hr (show P ∣ L*Q-(L*Q-P*T) by rw [sub_sub_cancel]; exact dvd_mul_right _ _) n
  exact piece_zero hm hh hu hv hw hq hs hl ht h hi (by unfold n; omega)

end J2.Moment
