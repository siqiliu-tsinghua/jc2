module

public import J2.Light.Probe
public import J2.GD.Light
public import J2.HundredEight.FourTerminal

/-! # The two components at a light root of integral height -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {a E F c k n r s : ℕ} {J z : K}

theorem arc (path : Shifts r s c k (center z P) (center z P) U V) :
    ∃ p : Polynomial K, p.eval 0 = z ∧ U = subst (x K) (y K+along p) P := by
  induction path with
  | refl => exact ⟨Polynomial.C z,by simp,by simp [center]⟩
  | @push _ _ _ i w _ t _ _ _ ih =>
    obtain ⟨p,hp,rfl⟩ := ih
    refine ⟨Polynomial.C w*Polynomial.X^i+p,by simp [t.ap.ne',hp],?_⟩
    simp [subst_subst,subst_along,shiftY,add_assoc]

variable [CharZero K]

theorem companion (hp : Starts P k) (hk : 0 < k) (he : E = a*k) (hc : c < a)
    (hj : localJac E F P Q = C J*x K^(E+F-c)) (hn : J ≠ 0)
    (hb : Deep a E P) : Deep a F Q := by
  have hq : Q ≠ 0 := by
    intro hq
    simp only [hq,localJac,radial,map_zero,mul_zero,sub_zero] at hj
    exact mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ (X_ne_zero _)) hj.symm
  obtain ⟨B,g,hg⟩ := layer_exists a 1 F hq
  have hB : B ≤ 0 := by
    by_contra! hpos
    have hce : c ≤ E := (le_of_lt hc).trans ((Nat.le_mul_of_pos_right a hk).trans_eq he.symm)
    have hl : Layer a 1 (↑E+↑F) (localJac E F P Q) c (Polynomial.C J) := by
      have hx := (layer_x_pow (K := K) a 1 (E+F-c)).C_mul hn
      rw [hj]
      constructor <;> rw [show (c:ℤ)-1*(↑E+↑F) = 0-1*↑(E+F-c:ℕ) by omega]
      · exact hx.top
      · rw [hx.row,mul_one]
    have hu : Bound (inward a (↑(1:ℕ))) P (-((a:ℤ)*k)) := by
      rw [Nat.cast_one,← Nat.cast_mul,← he]; exact hb
    let f := border (reindex (inward a (↑(1:ℕ))) (-((a:ℤ)*k)) 1 P)
    have hf : Layer a 1 E P 0 f := by
      constructor <;> rw [show 0-1*(E:ℤ) = -((a:ℤ)*k) by rw [he,Nat.cast_mul,one_mul,zero_sub]]
      · exact hp.top hu
      · exact (hu.border_reindex 1).symm
    have hd : f.natDegree = k := hp.column_degree (by omega) (by decide) hu
    have hh := hf.rel hg hl (by omega)
    unfold RowRel at hh
    rw [Int.cast_zero,zero_mul,zero_mul,eq_comm,mul_eq_zero] at hh
    exact hh.elim (mul_ne_zero (Int.cast_ne_zero.mpr hpos.ne') (hg.ne (by decide)))
      (mt Polynomial.derivative_eq_zero.mp (by rw [hd]; omega))
  exact hg.top.bound.mono (by omega)

theorem probes [IsAlgClosed K] (hp : Bound ordinary P E) (hq : Bound ordinary Q F)
    (hs : Starts (center z P) k) (hz : z ≠ 0) (hk : 0 < k) (he : E = a*k)
    (hc : c < a) (hj : localJac E F P Q = C J*x K^(E+F-c)) (hn : J ≠ 0)
    (ht : GD.lightTest E c k = false) :
    ∃ v : Probe K, v.z = z⁻¹ ∧ Deep a E (v.app (turn E P)) ∧ Deep a F (v.app (turn F Q)) := by
  have hj' : localJac E F (center z P) (center z Q) = C J*x K^(E+F-c) := by
    rw [center,localJac_subst_y,hj]; simp [y]
  obtain ⟨U,path,hu,hb⟩ := GD.light_lower hs hk (he ▸ Nat.mul_lt_mul_of_pos_right hc hk)
    hj' hn ht
  have hd : Deep a E U := by
    have hw := weaken (u := a) (v := 1) hb hk (by rw [one_mul,he])
    rw [Nat.cast_one,← Nat.cast_mul,← he] at hw
    exact hw
  obtain ⟨p,heq,rfl⟩ := arc path
  let W := y K+along p
  have hw : border W = Polynomial.X+Polynomial.C z := by simp [W,border_along,heq]
  have hv := companion (Q := subst (x K) W Q) (F := F) hu hk he hc
    (by rw [show y K+along p = W from rfl,localJac_subst_y,hj]; simp [W,along_dy,y]) hn hd
  obtain ⟨I,hi⟩ := inverse_to (W := W) (a := a) (by omega) hz (by simp [hw]) (E+F+a+1)
  obtain ⟨hI,ht'⟩ := inverse_border hz hw hi (by omega)
  exact ⟨⟨I,I,hI.trans_ne (inv_ne_zero hz),ht'⟩,hI,pull hp (hi.mono (by omega)) hd,
    pull hq (hi.mono (by omega)) hv⟩

end J2.Light
