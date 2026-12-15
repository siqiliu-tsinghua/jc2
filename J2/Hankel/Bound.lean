module

public import J2.Hankel.Zoom

/-! # The uniform two-point order bound for a rational power -/

@[expose] public section
noncomputable section
namespace J2.Hankel
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T U V Z : Plane K}
    {i j k m n N E F a b l : ℕ} {c : ℤ} {z : K}
    {f g h p q r u v w : K[X]}

theorem read_jet (t : Poly P Q m f) (hm : 0 < m) (hn : 0 < N) :
    ∃ B p, Read P Q B m N p ∧ border B = border P ∧ X^N ∣ f-p := by
  obtain ⟨B,R,s,e,h⟩ := t.jet hm hn
  refine ⟨B,_,⟨R,s,rfl⟩,e,X_pow_dvd_iff.mpr ?_⟩
  intro i hi
  rw [coeff_sub,slice_coeff,h i hi,sub_self]

variable [CharZero K] [IsAlgClosed K]

set_option maxHeartbeats 600000 in
theorem Triple.center_bound (t : Triple P Q B m N f g h) (hm : 0 < m)
    (he : border B = X^m) (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+4*E < N)
    (hh : (2*(E:ℤ)+i-2*F)*m < 4*E) : (det f g h).coeff i = 0 := by
  by_contra hn
  induction m using Nat.strong_induction_on generalizing P Q B f g h N i E F c with
  | h m im =>
    induction E using Nat.strong_induction_on generalizing P Q B f g h N i F c with
    | h E ie =>
      have hE := t.endpoint hm hs hc (by omega) hh hn
      obtain ⟨R,s,_⟩ := t.zero
      have hp := s.starts hm he (by omega)
      obtain ⟨a,b,ha,hb,hle,hw,ht⟩ := Residue.slope hp hm hE
      let n := b*N-a*m-2*a
      have hl : a*m+(2*a+n) ≤ b*N := by
        have h₁ := Nat.mul_lt_mul_of_pos_left hi hb
        rw [mul_add,mul_left_comm b 4] at h₁
        have := Nat.le_mul_of_pos_right a hm
        unfold n
        omega
      obtain ⟨p,q,r,s',hzoom⟩ := t.zoom hm he ha hb hw hl
      obtain ⟨j,hj,hj'⟩ := zoom_index hb hzoom hn
      have hN : j+4*(b*E-a*m) < n := zoom_precision hb hle hi hj
      have hs' := hs.change hp hm hc hle hw
      have hc' := shift_excess hc hle
      have hh' := zoom_bound hm hb hle hh hj
      have hE' := s'.endpoint hm hs' hc' (by omega) hh' hj'
      obtain ⟨z,l,D,u,v,w,hl,hlm,hz,e,d,hd⟩ :=
        s'.detect hm hs' hc' (by omega) hh' hj'
      have hjs := hs'.centered z
      have hcs := less_count hc' hlm
      have hhs := shrink hh' hl hlm
      rcases hlm.eq_or_lt with rfl|hlt
      · obtain ⟨hcop,hwide⟩ := ht (by omega)
        have heq := integer_of_full hp hm ha hb hcop hwide hw hz
        have hlt : b*E-a*l < E := by rw [heq,one_mul]; have := Nat.mul_pos ha hm; omega
        exact ie _ hlt d e hjs hcs hN hhs hd
      exact im _ hlt d hl e hjs hcs hN hhs hd

theorem Triple.bound (t : Triple P Q B m N f g h) (hm : 0 < m)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+4*E < N)
    (hh : (2*(E:ℤ)+i-2*F)*m < 4*E) : (det f g h).coeff i = 0 := by
  by_contra hn
  obtain ⟨z,k,D,p,q,r,hk,hl,_,hd,d,hd'⟩ := t.detect hm hs hc (by omega) hh hn
  exact hd' (d.center_bound hk hd (hs.centered z) (less_count hc hl) hi (shrink hh hk hl))

/-- The order of the two-point Hankel determinant of the polynomial
residues is at least 2(F-E) + 4E/m. -/
theorem bound (t : Poly P Q m f) (s : Poly P (y K*Q) m g)
    (u : Poly P (y K*(y K*Q)) m h) (hm : 0 < m) (hs : Ratio P Q E F c)
    (hc : c*m ≤ E) (hh : (2*(E:ℤ)+i-2*F)*m < 4*E) : (det f g h).coeff i = 0 := by
  let N := i+4*E+1
  have hn : 0 < N := Nat.zero_lt_succ _
  obtain ⟨B,p,a,ha,hp⟩ := read_jet t hm hn
  obtain ⟨_,q,b,hb,hq⟩ := read_jet s hm hn
  obtain ⟨_,r,d,hd,hr⟩ := read_jet u hm hn
  have e : Triple P Q B m N p q r :=
    ⟨a,b.swap a (hb.trans ha.symm),d.swap a (hd.trans ha.symm)⟩
  rw [det_congr hp hq hr (by unfold N; omega : i < N)]
  exact e.bound hm hs hc (Nat.lt_succ_self _) hh

end J2.Hankel
