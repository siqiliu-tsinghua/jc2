module

public import J2.CommonRow.Square
public import J2.Approx.WeightedLift

/-! # A square lift with poles marked at twelvefold sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


/-- Vertical polynomials have horizontal degree zero. The right-hand
sector on an integral chart records the opposite sign of the weight. -/
theorem vbound (f : K[X]) : Bound (axis 0) (vertical f) 0 ∧
    Bound (dir (-1) 1) (vertical f) f.natDegree := by
  have hx : Bound (axis 0) (vertical f) 0 := by
    intro d hd
    have hh := Approx.vertical_level (by decide : (0:ℤ) ≤ 0) f d hd
    rw [wt_dir,dir_one] at hh
    rw [wt_axis]; omega
  refine ⟨hx,fun d hd => ?_⟩
  have hw := Approx.vertical_bound f d hd
  rw [wt_dir] at hw ⊢
  omega

structure Marked (P Q : Plane K) (f : K[X]) (m : ℕ) : Prop where
  nz : f ≠ 0
  degree : f.natDegree = m
  left : border P = f^2
  right : border Q = f^3
  side : Bound (dir (-1) 1) P (2*(m:ℤ))
  gap : x K^20 ∣ Q^2-P^3
  sites : ∀ z, 1 < f.rootMultiplicity z →
    f.rootMultiplicity z = 12 ∧ Bound (inward 1 2) (center z P) (-24)

namespace Marked

variable [CharZero K] [IsAlgClosed K] (h : Marked P Q f m)
include h

private theorem divides (hi : 0 < i) (hl : i ≤ 6) (ht : border R = f)
    (he : P-R^2 = x K^i*U) (hn : border U ≠ 0) : f ∣ border U := by
  have ha := CommonRow.square_error h.left h.right ht h.nz
    ((pow_dvd_pow _ (show i*2+1 ≤ 20 by omega)).trans h.gap) he
  apply GD.dvd_of_orders h.nz
  intro z
  have hb := rootMultiplicity_le_rootMultiplicity_of_dvd (pow_ne_zero 2 hn) ha z
  rw [order_pow hn] at hb
  by_cases hp : 1 < f.rootMultiplicity z
  · obtain ⟨hz,hp⟩ := h.sites _ hp
    have hs : Starts (center z P) (2*12) := row_center_starts (h.left.trans_ne (pow_ne_zero _ h.nz))
      (by rw [h.left,order_pow h.nz,hz])
    have hr : ErrorRow P i (border U) := ⟨hi,hn,R,U,he,rfl⟩
    have hh := (hr.at_center z).order (a := 1) (b := 2) (by decide) hs hp (by decide)
    rw [hz,rootMultiplicity_eq_natTrailingDegree]
    omega
  omega

private theorem lift (i : ℕ) (hi : 0 < i) (hl : i ≤ 7) :
    ∃ R : Plane K, border R = f ∧ Bound (axis 0) R ((i:ℤ)-1) ∧
      Bound (dir (-1) 1) R m ∧ x K^i ∣ P-R^2 := by
  induction i,hi using Nat.le_induction with
  | base =>
    obtain ⟨hx,hy⟩ := vbound f
    rw [h.degree] at hy
    exact ⟨vertical f,border_vertical _,hx,hy,by
      rw [pow_one]
      exact x_dvd (by rw [map_sub,map_pow,h.left,border_vertical,sub_self])⟩
  | succ i hi ih =>
    obtain ⟨R,hr,hx,hy,U,he⟩ := ih (by omega)
    by_cases hu : border U = 0
    · exact ⟨R,hr,hx.mono (by omega),hy,by
        rw [he,pow_succ]; exact mul_dvd_mul_left _ (x_dvd hu)⟩
    obtain ⟨g,hg⟩ := h.divides hi (by omega) hr he hu
    have hn : g ≠ 0 := fun e => hu (by rw [hg,e,mul_zero])
    have hd : g.natDegree ≤ m+i := by
      have hb := h.side.sub (hy.pow 2)
      rw [he] at hb
      have ht : entry (x K^i*U) i (border U).natDegree ≠ 0 := by
        rw [entry_row,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hu
      have hw := hb _ (MvPolynomial.mem_support_iff.mpr ht)
      rw [wt_dir,idx_left,idx_right,hg,natDegree_mul h.nz hn,h.degree] at hw
      omega
    let W := MvPolynomial.C (2⁻¹:K)*vertical g
    obtain ⟨Z,hZ,hz⟩ := Approx.correction R W hi 2
    have h₂ : (2:K[X])*C (2⁻¹:K) = 1 := by
      rw [← map_ofNat C,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
    have hh : border (U-Z) = 0 := by
      simp only [map_sub,hz,hr,hg,show (2:ℕ)-1 = 1 by rfl,pow_one,Nat.cast_ofNat,
        W,map_mul,border_C,border_vertical]
      linear_combination -f*g*h₂
    refine ⟨R+x K^i*W,?_,(hx.mono (by omega)).add ?_,hy.add ?_,?_⟩
    · rw [map_add,map_mul,map_pow,border_x,zero_pow (by omega : i ≠ 0),zero_mul,add_zero,hr]
    · exact (((bound_x _ _).pow i).mul ((vbound g).1.C_mul _)).mono (by rw [show axis 0 0 = 1 by decide]; omega)
    · exact (((bound_x _ _).pow i).mul ((vbound g).2.C_mul _)).mono (by rw [dir_zero]; omega)
    · rw [hZ,← sub_sub,he,← mul_sub,pow_succ]
      exact mul_dvd_mul_left _ (x_dvd hh)

theorem result :
    ∃ R : Plane K, border R = f ∧ Bound (axis 0) R 6 ∧ Bound (dir (-1) 1) R m ∧
      x K^7 ∣ P-R^2 ∧ x K^7 ∣ Q-P*R ∧
      ∀ z, 1 < f.rootMultiplicity z → Bound (inward 1 2) (center z R) (-12) := by
  obtain ⟨R,hr,hx,hy,he⟩ := h.lift 7 (by decide) (by decide)
  refine ⟨R,hr,hx,hy,he,?_,?_⟩
  · have hn : border (Q+P*R) ≠ 0 := by
      rw [map_add,map_mul,h.left,h.right,hr,← pow_succ,← two_mul]
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ h.nz)
    apply x_pow_cancel_left hn
    rw [show (Q-P*R)*(Q+P*R) = Q^2-P^3+P^2*(P-R^2) by ring]
    exact dvd_add ((pow_dvd_pow _ (show 7 ≤ 20 by decide)).trans h.gap)
      (dvd_mul_of_dvd_right he _)
  intro z hz
  obtain ⟨ho,hp⟩ := h.sites _ hz
  have ht : Starts (center z P) (2*12) := row_center_starts (h.left.trans_ne (pow_ne_zero _ h.nz))
    (by rw [h.left,order_pow h.nz,ho])
  have hs : Starts (center z R) 12 := row_center_starts (hr.trans_ne h.nz) (by rw [hr,ho])
  have hd := map_dvd (center z) he
  rw [map_pow,map_sub,map_pow,show center z (x K) = x K by simp [center]] at hd
  exact hs.square_bound ht (by decide) hp hd (by decide) (by decide)

end Marked

end J2.Twenty375
