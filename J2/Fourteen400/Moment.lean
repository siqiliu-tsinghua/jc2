module

public import J2.Fourteen400.Split
public import J2.Minors.Reflect
public import J2.Residue.DoubleMoment

/-! # Opposite bounds for the leading two-by-two moment determinant -/

@[expose] public section
noncomputable section
namespace J2.Fourteen400
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V G S T : Plane K} {f g l A B W : K[X]} {u v z J a b : K} {i j k N m n : ℕ}

open Minors
variable {F : ℕ → Plane K}

omit [CharZero K] [IsAlgClosed K] in
private theorem determinant {a b c : K[X]} (ha : X^22 ∣ a) (hb : X^23 ∣ b)
    (hc : X^25 ∣ c) (hn : b.coeff 23 ≠ 0) : (a*c-b*b).coeff 46 ≠ 0 := by
  have he : X^(22+25) ∣ a*c := by rw [pow_add]; exact mul_dvd_mul ha hc
  obtain ⟨p,rfl⟩ := hb
  rw [coeff_X_pow_mul p 23 0] at hn
  rw [coeff_sub,X_pow_dvd_iff.mp he _ (by decide),zero_sub,
    mul_mul_mul_comm,← pow_add,coeff_X_pow_mul (p*p) (23+23) 0,coeff_zero_eq_eval_zero,
    eval_mul,← coeff_zero_eq_eval_zero]
  exact neg_ne_zero.mpr (mul_ne_zero hn hn)

private theorem reverse (t : Residue.Table P Q R 60 80 6) (hs : Source P Q 60 80 4)
    (ht : ∀ j, Residue.Table P (y K^j*Q) (F j) 60 (j+80) 6) :
    ((forward F 60 0)*(forward F 60 2)-(forward F 60 1)*(forward F 60 1)).coeff 46 = 0 := by
  have hs' : Source (invert 6 60 P) (invert 6 80 Q) 300 400 2 :=
    t.source hs (by decide) rfl rfl
  have ho : Moment.Order (invert 6 60 P) (invert 6 80 Q) 300 400 2 := by
    obtain ⟨a,ha⟩ := hs'
    rw [Moment.Order,ha]
    exact dvd_mul_left _ _
  have hr : Moment.Ratio (invert 6 60 P) (invert 6 80 Q) 300 400 2 := by
    simpa only [pow_one,mul_one] using (ho.power 1).as_ratio
  have h := Minors.ceiling (I := (Fin.val : Fin 2 → ℕ)) (J := Fin.val) (d := 1)
    (i := 46) (j := 218) t ht (by decide) (k := 126) rfl hr (by decide)
    (fun r => by omega) (fun s => by omega) (by simp [Fin.sum_univ_two]) (by decide)
  rw [Matrix.det_fin_two] at h
  exact h

theorem impossible_of_leading (hk : 0 < k) (hm : k < 20)
    (leading : ∀ {i j : ℕ} {v : K}, Value P (y K^j*Q) (3*k) 1024 i v →
      i ≤ 21+2*j → j ≤ 2 → i ≤ 24 → (v = 0 ↔ ¬(i = 23 ∧ j = 1)))
    (h : Data 3 4 20 4 20 6 P Q R f J)
    (hz : f.rootMultiplicity 0 = k) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4) : False := by
  choose F ht using MomentOrder.moment_table h.table (by decide) (by decide)
  have value (i j : ℕ) (hi : i ≤ 24) : Value P (y K^j*Q) (3*k) 1024 i ((forward F 60 j).coeff i) := by
    have p := (ht j).forward 1024
    have ho (a : K) : (border P).rootMultiplicity a = 3*f.rootMultiplicity a := by
      rw [h.first,order_pow h.monic.ne_zero]
    have hv := p.select_power (z := 0) (k := (3*k)) (i := i) (E := 60) (by rw [ho,hz])
      (by omega) (by omega) (by omega) (h.source.multiple (y K^j))
      (by
        intro a ha _
        rw [ho]
        have := hl a ha
        have ht' := mul_le_mul_of_nonneg_right (show (↑(60:ℕ):ℤ)+i-↑(4*20:ℕ) ≤ 4 by omega)
          (Int.natCast_nonneg (3*f.rootMultiplicity a))
        constructor <;> omega)
    rw [forward,slice_coeff]
    simpa only [center,map_zero,add_zero,subst_id] using hv
  apply determinant (a := forward F 60 0) (b := forward F 60 1) (c := forward F 60 2)
    ?_ ?_ ?_ ?_ (reverse h.table h.source ht)
  · apply X_pow_dvd_iff.mpr
    intro i hi
    exact (leading (value i 0 (by omega)) (by omega) (by decide) (by omega)).mpr (by omega)
  · apply X_pow_dvd_iff.mpr
    intro i hi
    exact (leading (value i 1 (by omega)) (by omega) (by decide) (by omega)).mpr (by omega)
  · apply X_pow_dvd_iff.mpr
    intro i hi
    exact (leading (value i 2 (by omega)) (by omega) (by decide) (by omega)).mpr (by omega)
  intro he
  exact (leading (value 23 1 (by decide)) (by decide) (by decide) (by decide)).mp he ⟨rfl,rfl⟩

theorem Scene.impossible (g : Scene P Q H l)
    (h : Data 3 4 20 4 20 6 P Q R f J)
    (hz : f.rootMultiplicity 0 = 14) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4) : False := by
  exact impossible_of_leading (by decide) (by decide) g.leading h hz hl

omit [CharZero K] [IsAlgClosed K] in
theorem shifted (h : Data 3 4 20 4 20 6 P Q R f J)
    (path : Shifts 3 4 4 k P Q U V) : ∃ S, Data 3 4 20 4 20 6 U V S f J := by
  induction path with
  | refl => exact ⟨_,h⟩
  | push _ t hl _ _ ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,g.shear t.ap (by omega) _⟩

theorem impossible (h : Data 3 4 20 4 20 6 P Q R f J)
    (hz : f.rootMultiplicity 0 = 14) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4) : False := by
  obtain ⟨_,_,_,_,path,g⟩ := scene (h.at_zero hz (by decide))
  obtain ⟨_,hh⟩ := shifted h path
  exact g.impossible hh hz hl

end J2.Fourteen400
