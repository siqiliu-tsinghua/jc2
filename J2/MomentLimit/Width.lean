module

public import J2.MomentLimit.Proportion
public import J2.MomentLimit.Double

/-! # Full width from a sharp first moment with zero ordinary residue -/

@[expose] public section
noncomputable section
namespace J2.MomentLimit
open Polynomial Residue Moment Light

variable {K : Type*} [Field K] {P Q B R S T : Plane K}
    {m k l a b E F i N : ℕ} {c : ℤ} {p q : Polynomial K}
variable {d s : ℕ}

theorem power_of_jac_at (hj : localJac E F P Q = x K^(E+F-s)*T) : Power P Q E F s := by
  refine ⟨Q,F,1,by simp,by simp,?_⟩
  rw [Order,hj,← Nat.cast_add]
  rw [show ((↑(E+F:ℕ):ℤ)-↑s).toNat = E+F-s by omega]
  exact dvd_mul_right _ _

theorem power_of_jac (hj : localJac E F P Q = x K^(E+F-1)*T) : Power P Q E F 1 := by
  simpa only [Nat.cast_one] using power_of_jac_at hj

variable [CharZero K] [IsAlgClosed K]

theorem single (h : Mark P Q m 0) (g : Mark P (y K*Q) m q)
    (hp : border P = X^m) (hq : Starts Q l)
    (hm : 0 < m) (hd : s < d) (hE : E = d*m) (hF : F = d*l)
    (hj : localJac E F P Q = x K^(E+F-s)*T) (hn : (border T).eval 0 ≠ 0)
    (ho : Odd l) (hh : ((E:ℤ)+i-F)*m = 2*E) (hi : q.coeff i ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hl : a*m < b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*m))) :
    ∃ z : K, (col (front P m a b)).rootMultiplicity z = m := by
  obtain ⟨B,R,hR,hB,he⟩ := (h.poly hp).jet hm (N := i+2*E+1) (by omega)
  obtain ⟨D,S,hS,hD,hf⟩ := (g.poly hp).jet hm (N := i+2*E+1) (by omega)
  have hme := (Nat.mul_le_mul_right m hd.le).trans_eq hE.symm
  apply full_at_cut hR (replace_factor hS hR (hD.trans hB.symm)) hm (hB.trans hp)
    (power_of_jac_at hj).as_ratio (by exact_mod_cast hme) (by omega) hh
    (fun j hj => (he j (by omega)).trans (coeff_zero _)) ((hf i (by omega)).trans_ne hi)
    ha hb hl hw
  intro z hz
  have heq := (joint_front_at (hR.starts hm (hB.trans hp) (by omega)) hq hm hE hF
    (by omega : E+F < E+F-s+d) hj hn ha hb hl hw).2 z
  let n := (col (front Q l a b)).rootMultiplicity z
  change _ = m*n at heq
  have hl' : l = 2*n := by
    apply Nat.eq_of_mul_eq_mul_right hm
    calc
      l*m = 2*(l*(col (front P m a b)).rootMultiplicity z) := by
        rw [← mul_left_comm, hz]
      _ = 2*n*m := by rw [heq]; ring
  obtain ⟨r,hr⟩ := ho
  omega

theorem full_width (h : Mark P Q m 0) (g : Mark P (y K*Q) m q)
    (hp : border P = X^m) (hq : Starts Q l)
    (hm : 0 < m) (hd : s < d) (hE : E = d*m) (hF : F = d*l)
    (hj : localJac E F P Q = x K^(E+F-s)*T) (hn : (border T).eval 0 ≠ 0)
    (ho : Odd l) (hh : ((E:ℤ)+i-F)*m = 2*E) (hi : q.coeff i ≠ 0) :
    ∃ G : Polynomial K, Deep d E (move G P) := by
  have he : 0 < E := hE ▸ Nat.mul_pos (by omega) hm
  suffices ∀ k : ℕ, (∀ a b : ℕ, 0 < a → 0 < b → Wide (front P m a b) → b*k < a) →
      ∃ G : Polynomial K, Deep d E (move G P) from
    this 0 (by simp; intros; assumption)
  intro k hv
  induction ht : E-k using Nat.strong_induction_on generalizing P Q T k with
  | h n ih =>
    have hs : Starts P m := ⟨by rw [hp]; exact (monic_X_pow m).ne_zero,by rw [hp]; simp⟩
    obtain ⟨a,b,ha,hb,hl,hw,hr⟩ := slope hs hm he
    rcases hl.eq_or_lt with heq|hlt
    · have hd' := weaken (u := d) (v := 1) hw hb (by
        rw [one_mul]
        apply le_of_mul_le_mul_right _ hm
        rw [heq,mul_comm d b,mul_assoc,← hE])
      rw [Nat.cast_one,← Nat.cast_mul,← hE] at hd'
      exact ⟨0,by simpa [move,moveY,Deep] using hd'⟩
    obtain ⟨hco,hwide⟩ := hr hlt
    have hs' : Split P P (front P m a b) 1 1 m a b := by
      refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hs.front_height ha b,1,1,
        one_ne_zero,one_ne_zero,?_⟩
      simp
    obtain ⟨z,hz⟩ := single h g hp hq hm hd hE hF hj hn ho hh hi ha hb hlt hw
    obtain rfl := hs'.integer hb hco hm hz
    rw [one_mul] at hlt
    have hc := hv a 1 ha hb hwide
    rw [one_mul] at hc
    have ha' := (Nat.le_mul_of_pos_right a hm).trans_lt hlt
    let U := subst (x K) (shiftY a z)
    have hG : move (-(C z*X^a)) = U := by simp [U,move,moveY,shiftY]
    have hm' := h.shift hm (-(C z*X^a))
    have hg := h.next g hm (-(C z*X^a))
    rw [hG] at hm' hg
    rw [mul_zero,add_zero] at hg
    have ht' : border (shiftY a z) = X := by simp [shiftY,ha.ne']
    have he' : border (U P) = X^m := by simp [U,border_subst,ht',hp]
    have hj' : localJac E F (U P) (U Q) = x K^(E+F-s)*U T := by
      rw [show U = subst (x K) (shiftY a z) from rfl,localJac_subst_y,hj]
      simp [shiftY,y]
    have hv' : ∀ a' b' : ℕ, 0 < a' → 0 < b' → Wide (front (U P) m a' b') → b'*a < a' := by
      intro a' b' ha'' hb'' hh'
      obtain ⟨hb₀,hh₀⟩ := shiftY_front hw z
      exact hh'.after ha'' hb'' hb₀ (hh₀.symm ▸ hs'.translate hz)
    obtain ⟨G,hv⟩ := ih (E-a) (by omega) hm' hg he' (hq.shift ht') hj'
      (by simpa [U,border_subst,ht'] using hn) a hv' rfl
    refine ⟨G-C z*X^a,?_⟩
    have hmove : move G (U P) = move (G-C z*X^a) P := by
      simp [U,move,moveY,shiftY,subst_subst,sub_eq_add_neg,add_comm,add_left_comm]
    rwa [← hmove]

end J2.MomentLimit
