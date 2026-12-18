module

public import J2.Orbit363.Alignment
public import J2.Moment.FactorWeight

/-! # Double contact of the test numerator -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



theorem moved_dvd (he : x K^4 ∣ P-S^22) (t δ : K) :
    x K^4 ∣ moved t δ P - moved t δ S^22 := by
  have hv := map_dvd (subst (x K) (shiftY 2 δ)) (map_dvd (center t) he)
  rw [map_pow,show center t (x K) = x K by simp [center],map_pow,subst_x,
    map_sub,map_pow,map_sub,map_pow] at hv
  exact hv

variable [CharZero K] [IsAlgClosed K]

theorem contact (hs : Starts P (22*d)) (h : k*d = 4)
    (hw : Bound (inward k 1) P (-88)) (he : x K^q ∣ P-S^22) (hq : 4 ≤ q) :
    Bound (inward (↑k) (↑(1:ℕ))) S (-((k:ℤ)*d)) ∧
    zoom k 1 S = x K^4 * focus k 1 d S := by
  have hp := fourWidth h hw
  have hd : 0 < d := Nat.pos_of_mul_pos_left (show 0 < k*d by omega)
  have hh := (starts_pow hs he.choose_spec (by omega) (by decide)).power_bound hs hd
    (by decide) hp he (by rw [Nat.one_mul,h]; exact hq) (by omega)
  refine ⟨hh,?_⟩
  have he' := zoom_eq (P := S) (a := k) (b := 1) (m := k*d) (by rw [Nat.cast_mul]; exact hh)
  rw [Nat.cast_mul,h] at he'
  exact he'

theorem Children.fitted (h : Children P d) (hd : 0 < d)
    (he : x K^4 ∣ P-S^22) (hr : 0 < r) (ht : (border P).rootMultiplicity t = r) :
    ∃ l : ℕ, ∃ δ : K, l*r = 88 ∧
      Bound (inward l 1) (moved t δ P) (-88) ∧ x K^4 ∣ zoom l 1 (moved t δ S) := by
  have hn : border P ≠ 0 := by intro hh; have := h.degree; rw [hh,natDegree_zero] at this; omega
  obtain ⟨l,e,δ,h₁,rfl,hb⟩ := h.reach t r hr ht
  have hs := moved_start (row_center_starts hn ht) δ
  exact ⟨l,δ,four h₁,hb,_,(contact hs h₁ hb (moved_dvd he t δ) le_rfl).2⟩

theorem Children.kill {c : ℤ} (h : Children P d) (hd : 0 < d)
    (he : x K^4 ∣ P-S^22) (hc : c ≤ 0) (hs : Source P Q 88 264 c)
    (hd' : d ≤ 2) (hp : Piece P ((G*S^j)*Q) U V (22*d) N) (hi : i+2*88 < N)
    (hv : entry V i (22*d-1) ≠ 0) (hsmall : i+2*d < 182+4*j) : False := by
  obtain ⟨t,r,B,W,hr,hr',ht,hW,hB,hn⟩ := hp.pole (by omega) (by omega : i < N) hv
  obtain ⟨l,δ,hl,hb,hs'⟩ := h.fitted hd he hr ht
  have h₀ : Value (center t P) (center t ((G*S^j)*Q)) r N i (entry W i (r-1)) :=
    ⟨_,_,hW,hB,rfl⟩
  obtain ⟨U',V',hw,hu,he'⟩ := h₀.shift hr (by decide : 0 < 2) δ
  rw [map_mul,map_mul] at hw
  have hv' := (hs.centered t).shear 2 δ
  have hx : Bound (inward (↑l) (↑(1:ℕ))) (moved t δ P) (-((l:ℤ)*r)) := by
    rw [← Nat.cast_mul,hl]; exact hb
  have hh := hw.factor_weight hr hu hi (he'.trans_ne hn) hv'
    ((mul_nonpos_of_nonpos_of_nonneg hc (Int.natCast_nonneg r)).trans (by decide))
    (Nat.pos_of_mul_pos_right (show 0 < l*r by omega)) (by decide : 0 < 1)
    hl.le hx (L := 4*j) (by
      rw [map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hs' j) _)
  have hx := mul_le_mul_of_nonneg_right
    (show (88:ℤ)+i-264-↑(4*j:ℕ) ≤ 5-2*d by omega) (Int.natCast_nonneg r)
  interval_cases d <;> norm_num at hh hx hr' <;> omega

end J2.Orbit363
