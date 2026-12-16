module

public import J2.FourteenSix.Split
public import J2.Minors.Reflect
public import J2.Residue.DoubleMoment
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # The two-by-two moment determinant at the fourteenfold point -/

@[expose] public section
noncomputable section
namespace J2.FourteenSix
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V G : Plane K} {f g l A B W : K[X]} {u v z J : K} {i j k N m n : ℕ}

open Minors
variable {S : Plane K} {T : ℕ → Plane K}

omit [CharZero K] [IsAlgClosed K] in
private theorem determinant {a b c : K[X]} (ha : X^7 ∣ a) (hb : X^7 ∣ b)
    (hc : X^8 ∣ c) (hn : b.coeff 7 ≠ 0) : (a*c-b*b).coeff 14 ≠ 0 := by
  have he : X^(7+8) ∣ a*c := by rw [pow_add]; exact mul_dvd_mul ha hc
  obtain ⟨p,rfl⟩ := hb
  rw [coeff_X_pow_mul p 7 0] at hn
  rw [coeff_sub,X_pow_dvd_iff.mp he _ (by decide),zero_sub,
    mul_mul_mul_comm,← pow_add,coeff_X_pow_mul (p*p) (7+7) 0,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero]
  exact neg_ne_zero.mpr (mul_ne_zero hn hn)

private theorem reverse (t : Residue.Table P Q R 36 90 4)
    (u : Residue.Table (P^2) Q S 72 90 4) (hs : Source P Q 12 30 2)
    (ht : ∀ j, Residue.Table (P^2) (y K^j*Q) (T j) 72 (j+90) 4) :
    ((forward T 72 0)*(forward T 72 2)-(forward T 72 1)*(forward T 72 1)).coeff 14 = 0 := by
  have hs' : Source (invert 4 36 P) (invert 4 90 Q) 132 330 2 :=
    t.source hs (by decide) rfl rfl
  have ho : Moment.Order (invert 4 36 P) (invert 4 90 Q) 132 330 2 := by
    obtain ⟨a,ha⟩ := hs'
    rw [Moment.Order,ha]
    exact dvd_mul_left _ _
  have hr : Moment.Ratio (invert 4 72 (P^2)) (invert 4 90 Q) 264 330 2 := by
    have he : invert 4 72 (P^2) = (invert 4 36 P)^2 := by
      unfold invert
      rw [← t.first.reindex_pow];rfl
    rw [he]
    simpa only [pow_one,mul_one] using (ho.power 1).denominator (by decide : 0 < 2)
  have h := Minors.ceiling (I := (Fin.val : Fin 2 → ℕ)) (J := Fin.val) (d := 1)
    (i := 14) (j := 146) u ht (by decide) (k := 76) rfl hr (by decide)
    (fun r => by omega) (fun s => by omega) (by simp [Fin.sum_univ_two]) (by decide)
  rw [Matrix.det_fin_two] at h
  exact h

theorem impossible (h : Data 2 5 6 2 18 4 P Q R f J)
    (hz : f.rootMultiplicity 0 = 14) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 3) : False := by
  obtain ⟨S,u⟩ := Residue.table (h.table.monic.pow 2) (by decide) (by decide : 0 < 4)
    (level_pow h.table.first 2) h.table.second
  choose T ht using MomentOrder.moment_table u (by decide) (by decide)
  have value (i j : ℕ) (hi : i ≤ 7) : Value (P^2) (y K^j*Q) 56 256 i ((forward T 72 j).coeff i) := by
    have p := (ht j).forward 256
    have ho (a : K) : (border (P^2)).rootMultiplicity a = 2*(2*f.rootMultiplicity a) := by
      rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero]
    have hv := p.select_rational (z := 0) (k := 56) (i := i) (E := 24) (by rw [ho,hz])
      (by decide) (by decide) (by omega) ((h.source.multiple (y K^j)).denominator (by decide : 0 < 2))
      (by
        intro a ha _
        rw [ho]
        have := hl a ha
        constructor
        · omega
        interval_cases i <;> omega)
    rw [forward,slice_coeff]
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hv
  have g := h.at_zero hz (by decide)
  have zero (j : ℕ) (hj : j ≤ 2) : X^7 ∣ forward T 72 j := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    exact (leading g (value i j hi.le) hi.le hj (by omega)).mpr (by omega)
  apply determinant (zero 0 (by decide)) (zero 1 (by decide)) (c := forward T 72 2) ?_ ?_
    (reverse h.table u h.source ht)
  · apply X_pow_dvd_iff.mpr
    intro i hi
    exact (leading g (value i 2 (by omega)) (by omega) (by decide) (by omega)).mpr (by omega)
  intro he
  exact (leading g (value 7 1 le_rfl) le_rfl (by decide) (by omega)).mp he ⟨rfl,rfl⟩

theorem branch (h : Branch P Q H z 66 2 5 48 18 3 1 6 2 14) : False := by
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 3) (by decide) (by decide +kernel)
  apply impossible (g.translate (z^3))
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C];simp),eval_add,eval_X,eval_C,zero_add,hz]
  intro a ha
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C];simp),eval_add,eval_X,eval_C]
  exact hl _ (by simpa using ha)

end J2.FourteenSix
