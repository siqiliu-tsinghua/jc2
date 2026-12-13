module

public import J2.Approx.PowerRow

/-! # Simple clusters when the Jacobian source has higher order corrections -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q W : Plane K} {r s D N a b A B : ℕ}

def Reached (P Q : Plane K) (r s A B : ℕ) :=
  Bound (inward A B) P (-((A:ℤ)*r)) ∧ Bound (inward A B) Q (-((A:ℤ)*s))

/-- Compare the two separate first slopes and retain both old terms. -/
theorem tie_before (hp : Starts P r) (hq : Starts Q s)
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hn : ¬ Reached P Q r s A B) :
    ∃ a b, Tie P Q r s 1 a b ∧ a*B < b*A := by
  obtain ⟨i,j,hi,hj,_,hp',wp⟩ := slope hp hr (Nat.mul_pos hr hA)
  obtain ⟨k,l,hk,hl,_,hq',wq⟩ := slope hq hs (Nat.mul_pos hs hA)
  have small {u v n : ℕ} (h : u*B < v*A) (hn : 0 < n) : u*n < v*(n*A) := by
    rw [mul_comm n,← mul_assoc]
    have ht := Nat.le_mul_of_pos_right u hB
    exact Nat.mul_lt_mul_of_pos_right (ht.trans_lt h) hn
  rcases le_total (i*l) (k*j) with ht | ht
  · have hq'' := weaken hq' (u := i) (v := j) hl (by rwa [mul_comm j])
    have h : i*B < j*A := by
      by_contra! hh
      rw [mul_comm i,mul_comm j] at hh
      exact hn ⟨weaken hp' hj hh,weaken hq'' hj hh⟩
    obtain ⟨hc,hw⟩ := wp (small h hr)
    refine ⟨i,j,⟨hi,hj,hc,?_,?_,.inl ?_⟩,h⟩ <;> simpa
  · have hp'' := weaken hp' (u := k) (v := l) hj (by rwa [mul_comm l])
    have h : k*B < l*A := by
      by_contra! hh
      rw [mul_comm k,mul_comm l] at hh
      exact hn ⟨weaken hp'' hl hh,weaken hq' hl hh⟩
    obtain ⟨hc,hw⟩ := wq (small h hs)
    refine ⟨k,l,⟨hk,hl,hc,?_,?_,.inr ?_⟩,h⟩ <;> simpa

/-- Only the order of the source is needed below the critical slope. -/
structure Perturbed (P Q : Plane K) (r s D N : ℕ) : Prop where
  rp : 0 < r
  sp : 0 < s
  cop : Nat.Coprime r s
  first : Starts P r
  second : Starts Q s
  source : x K^N ∣ localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q

namespace Perturbed

theorem move (h : Perturbed P Q r s D N) (ha : 0 < a) (z : K) :
    Perturbed (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) r s D N := by
  refine ⟨h.rp,h.sp,h.cop,h.first.shift (by simp [shiftY,ha.ne']),
    h.second.shift (by simp [shiftY,ha.ne']),?_⟩
  rw [localJac_subst_y,show pderiv 1 (shiftY a z) = 1 by simp [shiftY,x,y],mul_one]
  simpa only [map_pow,subst_x] using map_dvd (subst (x K) (shiftY a z)) h.source

theorem vanish (h : Perturbed P Q r s D N) (t : Tie P Q r s 1 a b)
    (hl : a*(r+s-1) < b*N) :
    localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) (front P (r*1) a b) (front Q (s*1) a b) = 0 := by
  unfold front
  rw [← t.first.face_localJac t.second]
  have hh : Bound (inward a b) (localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q) (-((b:ℤ)*N)) := by
    intro m hm
    have he := Nat.mul_le_mul_left b (x_order_le h.source hm)
    rw [wt_inward,neg_le_neg_iff]
    exact_mod_cast he.trans (Nat.le_add_right _ (a*m 1))
  apply hh.face_zero
  rw [inward_one,mul_one,mul_one]
  have := h.rp
  have hlt : a*(r+s-1)+a < b*N+a := Nat.add_lt_add_right hl _
  have he : a*(r+s-1)+a = a*r+a*s := by
    rw [← Nat.mul_succ,show (r+s-1).succ = r+s by omega,Nat.mul_add]
  rw [he] at hlt
  have hlt' : (a:ℤ)*r+a*s < b*N+a := by exact_mod_cast hlt
  omega

variable [CharZero K]

theorem split (h : Perturbed P Q r s D N) (t : Tie P Q r s 1 a b)
    (hl : a*(r+s-1) < b*N) (hd : a < b*D) : ∃ H, Split P Q H r s 1 a b := by
  have hp : Starts P (r*1) := by simpa using h.first
  have hq : Starts Q (s*1) := by simpa using h.second
  -- For the Euler identity only the weight, not the order of the source, is used.
  have hc : Cut r s D D 1 a b (b*D-a) (b*D-a) :=
    ⟨t.ap,t.bp,t.coprime,by omega,by omega,by omega,by omega,
      Nat.le_mul_of_pos_left _ (by have := h.rp; omega)⟩
  have hj := hc.ordinary_commute (homogeneous_face _ _ _) (homogeneous_face _ _ _)
    (h.vanish t hl)
  have hf (F : Plane K) (n : ℕ) : IsWeightedHomogeneous (-(inward a b)) (front F (n*1) a b)
      (n*(a:ℤ)) := by
    simpa [front,mul_comm (a:ℤ)] using homogeneous_neg_iff.mpr
      (homogeneous_face (inward a b) (-((a:ℤ)*↑(n*1:ℕ))) F)
  obtain ⟨H,α,β,hn,hw,hα,hβ,hP,hQ⟩ := commonPower_of_jac_zero (Nat.cast_pos.mpr t.ap)
    h.rp h.sp h.cop (hp.top t.first).ne (hq.top t.second).ne (hf P r) (hf Q s) hj
  change front P (r*1) a b = C α * H^r at hP
  change front Q (s*1) a b = C β * H^s at hQ
  obtain ⟨y,hy⟩ := top_exists (axis 1) hn
  have htop := hp.front_height t.ap b
  rw [hP,Nat.cast_mul] at htop
  have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.rp.ne' : (r:ℤ) ≠ 0)
    (((hy.pow r).C_mul hα).unique htop)
  subst y
  refine ⟨H,hn,by simpa using homogeneous_neg_iff.mpr hw,?_,hy,α,β,hα,hβ,hP,hQ⟩
  by_contra hh
  obtain ⟨i,j,hm⟩ := (not_wide_iff hn).mp hh
  rcases t.wide with hwide | hwide
  · rw [hP] at hwide
    exact hwide.not_mono ((hm.pow _).C_mul hα)
  · rw [hQ] at hwide
    exact hwide.not_mono ((hm.pow _).C_mul hβ)

theorem reach [IsAlgClosed K] (h : Perturbed P Q r s D N)
    (ha : 0 < A) (hb : 0 < B) (hd : A ≤ B*D) (he : A*(r+s-1) ≤ B*N) :
    ∃ U V, Shifts r s A 1 P Q U V ∧ Perturbed U V r s D N ∧ Reached U V r s A B := by
  suffices ∀ {U V : Plane K} {l : ℕ}, Shifts r s A 1 P Q U V → Perturbed U V r s D N →
      (∀ {i : ℕ}, Tie U V r s 1 i 1 → l < i) →
      ∃ U V, Shifts r s A 1 P Q U V ∧ Perturbed U V r s D N ∧ Reached U V r s A B from
    this (l := 0) .refl h (fun t => t.ap)
  intro U V l path g hg
  induction hn : A-l using Nat.strong_induction_on generalizing U V l with
  | h n ih =>
    by_cases hh : Reached U V r s A B
    · exact ⟨_,_,path,g,hh⟩
    obtain ⟨i,j,t,ht⟩ := tie_before g.first g.second g.rp g.sp ha hb hh
    have hd' : i < j*D := by
      apply Nat.lt_of_mul_lt_mul_right (a := B)
      exact ht.trans_le (by rw [mul_assoc,mul_comm D]; exact Nat.mul_le_mul_left _ hd)
    have he' : i*(r+s-1) < j*N := by
      apply Nat.lt_of_mul_lt_mul_left (a := B)
      have hx := Nat.mul_lt_mul_of_pos_right ht (show 0 < r+s-1 by
        have := g.rp; have := g.sp; omega)
      rw [mul_comm i,mul_assoc,mul_assoc] at hx
      rw [mul_left_comm B j]
      exact hx.trans_le (Nat.mul_le_mul_left j he)
    obtain ⟨H,hH⟩ := g.split t he' hd'
    have hj := le_antisymm (hH.width t.ap t.bp t.coprime) t.bp
    subst j
    have deg := hH.degree t.bp
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (col H)
      (Polynomial.degree_ne_of_natDegree_ne (n := 0) (by omega))
    have hz' := le_antisymm ((order_le_degree _ z).trans_eq deg)
      ((Polynomial.rootMultiplicity_pos (hH.col_ne t.bp)).mpr hz)
    have hi : i < A := (Nat.le_mul_of_pos_right _ hb).trans_lt (by simpa using ht)
    exact ih (A-i) (by have := hg t; omega) (.push path t hi hH hz') (g.move t.ap z)
      (fun t' => by simpa using hH.after t hz' t') rfl

end Perturbed

end J2
