module

public import J2.Poles.ClockTwo
public import J2.Poles.FourCases

/-! # The first fractional exterior slope at triple height and area exponent two -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {A : ℤ}
    {m n E F : ℕ} {J : K}

theorem before_three_halves (hy : 0 < w 1) (hl : w 1 < w 0) (hu : 2*w 0 < 3*w 1) :
    Gaps 4 (faceCol w A P) := by
  intro i j hi hj hij
  have h₀ := between (p := 1) hy (by omega) (by omega) le_rfl hi hj hij
  by_contra! he
  obtain ⟨d,hd,he'⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he'] at h₁
  rw [wt_pair,ht',show j = i+3 by omega,Nat.cast_add,Nat.cast_ofNat] at h₂
  have hx : 0 < w 0 := by omega
  have ha : (t 0:ℤ)+2 < d 0 := lt_of_mul_lt_mul_right (by
    linear_combination h₁.symm + h₂ + hu) hx.le
  have hb : (d 0:ℤ) < t 0+3 := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + 3*hl) hx.le
  omega

namespace OuterOrders
variable [CharZero K] [IsAlgClosed K] (h : OuterOrders P m E) (hm : m = 3*E)
include h hm

theorem three_halves (hp : Level (dir 1 1) P m) (hf : MonoRow (dir 1 1) P m) :
    Level (dir 3 2) P m := by
  have he := h.ep
  have hh := (hf.top (dir 3 2)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hh hn
  let v := blend (dir 1 1) (dir 3 2) u t
  have hx : v 0 = u+3*t := by simp [v,blend]; ring
  have hy : v 1 = u+2*t := by simp [v,blend]; ring
  rw [show u*(↑m*dir 1 1 1)+t*(↑m*dir 3 2 1) = ↑m*v 1 by rw [hy]; simp; ring] at hb hd
  change Level v P m at hb
  have hgap : Gaps 4 (faceCol v (↑m*v 1) P) :=
    before_three_halves (by omega) (by omega) (by omega)
  have ht' := top_of_mem hb h.vertex (by simp [wt_idx])
  have hn' := ht'.faceCol_ne (by omega : v 0 ≠ 0)
  have hdeg := hb.faceCol_degree h.vertex (by omega) (by omega)
  have hz : (faceCol v (m*v 1) P).rootMultiplicity 0 = m := by
    apply le_antisymm ((order_le_degree _ _).trans_eq hdeg)
    by_contra! hz
    obtain ⟨a,_,ha,ha'⟩ := hgap.order_at_zero hn' (hz.trans_eq hdeg.symm)
    have hh' : v 0*E < m*v 1 := by
      rw [hm,Nat.cast_mul,Nat.cast_ofNat]
      have := mul_lt_mul_of_pos_right (show v 0 < 3*v 1 by omega) (Int.natCast_pos.mpr he)
      linear_combination this
    have := Nat.le_of_dvd ha (h.orders (by omega) (by omega) hh' ht' a)
    omega
  have hmono := zero_mono hb h.vertex (by omega : 0 < v 0) (by omega) hz
  rw [hmono.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

theorem triple_root (hp : Level (dir 1 1) P m)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+2 = E+F) :
    (∃ a : K, PureRow (dir 1 1) P m a) ∨
      ∃ a : K, (faceCol (dir 1 1) m P).rootMultiplicity a = 2*E := by
  by_cases hh : ∃ a : K, PureRow (dir 1 1) P m a
  · exact .inl hh
  have he := h.ep
  obtain ⟨_,a,ha,hd⟩ := outer_pole hj hn hc h.vertex (by omega) (by omega)
    (by decide) (by decide) (by simp; omega) hp hh
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne (by decide)
  have hdeg := hp.faceCol_degree h.vertex (by decide) (by decide)
  have hlt := lt_of_le_of_ne ((order_le_degree _ a).trans_eq hdeg)
    (fun he => hh ⟨a,full_multiplicity hf hdeg he⟩)
  simp only [dir_zero,dir_one,mul_one,one_mul] at ha hd hlt
  have hdiv : 2*E ∣ (faceCol (dir 1 1) m P).rootMultiplicity a := by
    rw [show (m:ℤ)-E = ↑(2*E:ℕ) by omega,show (↑(2:ℕ):ℤ)-1 = 1 by norm_num,
      one_mul] at hd
    exact Int.natCast_dvd_natCast.mp hd
  have := Nat.le_of_dvd ha hdiv
  have hv := Nat.le_of_dvd (show 0 < m-(faceCol (dir 1 1) m P).rootMultiplicity a by omega)
    (Nat.dvd_sub (show E ∣ m by rw [hm]; exact dvd_mul_left ..)
      (dvd_trans (dvd_mul_left E 2) hdiv))
  exact .inr ⟨a,by omega⟩

end OuterOrders

end J2.Poles
