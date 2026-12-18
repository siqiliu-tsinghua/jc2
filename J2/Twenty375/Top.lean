module

public import J2.Twenty375.Contact
public import J2.Residue.Common
public import J2.Moment.Bound

/-! # The residual has first row thirty and reaches the degree bound -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


private theorem far (he : G^3*Q-P*R = x K^i*U) (hu : border U ≠ 0)
    (hd : x K^m ∣ chart z (G^3*Q-P*R)) :
    m ≤ i+(border U).rootMultiplicity z := by
  have hh := deep_of_zoom (P := center z (G^3*Q-P*R)) (l := 1) hd
  unfold Light.Deep at hh
  have hv : center z (G^3*Q-P*R) = x K^i*center z U := by rw [he,map_mul,map_pow]; simp [center]
  rw [hv] at hh
  have hs := row_center_starts hu (z := z) rfl
  have ht := Bound.order_row (a := 1) (b := 1) (k := m) (by simpa using hh :
    Bound (inward 1 1) (x K^i*center z U) (-((1:ℤ)*m))) hs.ne
  simpa only [one_mul,hs.ord] using ht

variable [CharZero K] [IsAlgClosed K]

private theorem Fixed.full (h : Fixed P Q f z J a b) (hn : (border G).eval 0 ≠ 0)
    (hg : Bound (dir 1 1) G n) (hr : Bound (dir 1 1) R (↑(26+3*n:ℕ)))
    (hd : x K^(67+3*n) ∣ chart z (G^3*Q-P*R)) :
    ∃ U, G^3*Q-P*R = x K^30*U ∧ border U ≠ 0 ∧ (border U).natDegree = 46+3*n := by
  have hv : G^3*Q-P*R ≠ 0 := fun e => h.axis hn (by rw [e]; exact dvd_zero _)
  obtain ⟨i,U,he,hu⟩ := first_nonzero_row hv
  have hh : Level (dir 1 1) (x K^i*U) (76+3*n) := by
    rw [← he,Level,dir_one]
    exact (((hg.pow 3).mul h.secondLevel).mono (by omega)).sub
      ((h.firstLevel.mul hr).mono (by omega))
  have hx := hh.first_row hu
  have hz := far he hu hd
  have hw := Cover.two_orders hu h.zn
  obtain ⟨hi,h₁,h₂⟩ := h.row hn he hu
  have : i = 30 := by omega
  subst i
  exact ⟨U,he,hu,by omega⟩

def Reaches (P : Plane K) (m : ℕ) : Prop :=
  x K^30 ∣ face (dir 1 1) m P ∧ ¬ x K^31 ∣ face (dir 1 1) m P

theorem Fixed.top (h : Fixed P Q f z J a b) (hn : (border G).eval 0 ≠ 0)
    (hg : Bound (dir 1 1) G n) (hr : Bound (dir 1 1) R (↑(26+3*n:ℕ)))
    (hd : x K^(67+3*n) ∣ chart z (G^3*Q-P*R)) :
    Reaches R (26+3*n) := by
  obtain ⟨U,he,hu,hU⟩ := h.full hn hg hr hd
  let w := dir 1 1
  let M := (↑(26+3*n:ℕ):ℤ)
  have hj : face w (50+M) (G^3*Q-P*R) = -(face w 50 P*face w M R) := by
    have hl : 3*(n:ℤ)+75 < 50+M := by unfold M; omega
    rw [map_sub,((hg.pow 3).mul h.secondLevel).face_zero hl,h.firstLevel.face_mul hr,
      zero_sub]
  have hp : border (face w 50 P) ≠ 0 := by
    intro e
    have hw : wt w (idx 0 50) = 50 := by simp [w,wt_dir]
    have ht : (border P).natDegree = 50 := by rw [h.first,natDegree_pow,h.degree]
    have hv : (border P).coeff 50 ≠ 0 := by
      rw [← ht,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero))
    have hh := congrArg (fun p : K[X] => p.coeff 50) e
    rw [border_coeff,coeff_face,ite_eq_left hw,← border_coeff,coeff_zero] at hh
    exact hv hh
  constructor
  · apply x_pow_cancel hp
    have hh := Moment.face_divisible (show x K^30 ∣ G^3*Q-P*R from ⟨U,he⟩) w (50+M)
    rwa [hj,dvd_neg] at hh
  intro hv
  have hu' : x K^31 ∣ face w (50+M) (G^3*Q-P*R) := by
    rw [hj,dvd_neg]; exact dvd_mul_of_dvd_right hv _
  have ht := x_dvd_entry hu' (by decide : 30 < 31) (46+3*n)
  have hw : wt w (idx 30 (46+3*n)) = 50+M := by
    unfold w M; rw [wt_dir,idx_left,idx_right]; omega
  rw [he,entry,coeff_face,ite_eq_left hw,← entry,entry_row,← hU,coeff_natDegree] at ht
  exact leadingCoeff_ne_zero.mpr hu ht

end J2.Twenty375
