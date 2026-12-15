module

public import J2.FourteenB.Split

/-! # The two forced orders for a separated quartic -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}
variable {D : ℕ} {B T : ResidueField O}
variable {X Y Z H : O}

variable [CharP (ResidueField O) 5]

structure Single (s : Setup O) (r : Gauge O 2200) (τ b l u v c : O) : Prop
    extends Diagram s r 1001 τ b l u v c where
  three : red τ = 3
  second : r.π^550 ∣ u
  third : r.π^825 ∣ v
  fourth : r.π^1100 ∣ c

namespace Single
variable (h : Single s r τ b l u v c)
include h

theorem late (hn : 0 < n) (hn' : n ≤ 1001) :
    Nonempty (View high 440 550 825 1100 n (s.w.map (proj r.π n))
      (proj r.π n τ) (proj r.π n b) (proj r.π n l) (proj r.π n u)
      (proj r.π n v) (proj r.π n c)) :=
  h.read hn hn' hn' h.refined.2.1 h.second h.third h.fourth high_verified

theorem off (hb : Digit r 200 b B) (he : Scaled r s.w X Y Z H) (hh : red H ≠ 0) :
    r.π^1001 ∣ v ∧ Digit r 1000 (response s.w 4) (3*B^5) := by
  let := r.char (by decide : 0 < 1001) (by decide)
  obtain ⟨q⟩ := h.late (by decide : 0 < 1001) le_rfl
  have h₅ := he.fifth hh (s.fourth_bound r (by decide))
  have e := q.off5
  rw [response_map,vanish.mpr ((pow_dvd_pow _ (by decide : 1001 ≤ 1040)).trans h₅)] at e
  have ht : IsUnit τ := (residue_ne_zero_iff_isUnit _).mp (by
    rw [h.three]
    simpa using (show ((3:ℕ):E) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff E 5];decide))
  have hv := ((ht.map (proj r.π 1001)).pow 3).mul_right_eq_zero.mp e.symm
  refine ⟨vanish.mp hv,?_⟩
  have hd := (hb.pow 5).mul_left (τ^2+2*τ^3)
  have hr : red (τ^2+2*τ^3) = 3 := by
    rw [map_add,map_pow,map_mul,map_ofNat,map_pow,h.three]
    linear_combination 12*five E
  rw [hr] at hd
  apply hd.congr (by decide : 1000 < 1001)
  rw [← response_map,q.off4,hv,mul_zero,zero_add]
  simp only [map_mul,map_add,map_pow,map_ofNat]

theorem constraint (hB : B ≠ 0) (hb : Digit r 200 b B)
    (he : Scaled r s.w X Y Z H) (hh : red H ≠ 0) (hx : red X ≠ 0)
    (hn : red X ≠ B^2*red H) : LogBlock.Level (r.π^600) u ∧ r.π^1001 ∣ v := by
  obtain ⟨hv,hr⟩ := h.off hb he hh
  have hl : LogBlock.Level (r.π^600) (s.w.coeff 4) := by
    apply LogBlock.Level.cancel (x:=r.π^400) _ (pow_ne_zero _ r.nz)
    rw [← pow_add]
    refine (hr.level (mul_ne_zero ?_ (pow_ne_zero _ hB))).trans (he.link hx hh).symm
    simpa using (show ((3:ℕ):E) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff E 5];decide)
  let := r.char (by decide : 0 < 601) (by decide)
  obtain ⟨q⟩ := h.late (by decide : 0 < 601) (by decide)
  have hk := q.late4
  rw [coeff_map,← map_pow,← map_ofNat (proj r.π 601),← map_mul,← map_add] at hk
  have hm : r.π^600 ∣ u := by
    have hu : IsUnit (4:O) := by simpa using number_unit O (n:=4) (by decide)
    apply hu.dvd_mul_left.mp
    exact (dvd_add_left (hb.pow 3).dvd).mp ((hl.congr (by decide : 600 < 601) hk.symm).dvd)
  obtain ⟨t,ht⟩ := r.digit hm
  refine ⟨ht.level ?_,hv⟩
  intro hz
  have wd := ((ht.mul_left 4).add (hb.pow 3)).congr (by decide : 600 < 601) hk
  rw [hz,mul_zero,zero_add] at wd
  have e := (((wd.mul_left 343).mul (Digit.scale r 400 X)).add
    ((hr.mul_left 19).mul_right H)).of_zero he.band.minus
  rw [map_ofNat,map_ofNat] at e
  apply hn
  apply mul_left_cancel₀ (pow_ne_zero 3 hB)
  linear_combination 2*e+(-137*B^3*red X-23*B^5*red H)*five E

theorem orders [IsAlgClosed K] : LogBlock.Level (r.π^600) u ∧ r.π^1001 ∣ v := by
  obtain ⟨B,hB,hb⟩ := h.refined.2.2.digit
  obtain ⟨X,Y,Z,H,he⟩ := scaled r s.test
  obtain ⟨hx,hh,hn⟩ := h.survive hB hb he
  exact h.constraint hB hb he hh hx hn

end Single

end J2.FourteenB
