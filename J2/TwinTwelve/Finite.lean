module

public import J2.TwinTwelve.Axis
public import J2.TwinTwelve.Short

/-! # A zero residue at the origin precludes both six plus six configurations -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {A B D L T W p q u r R V : K[X]} {a b c d e k l s t : K} {m n i : ℕ}
    {P Q H : Plane K} {f : K[X]} {J z w : K}
    {F G : ℕ → Plane K → Plane K → Plane K}

def raw (p q : K[X]) (a b c d e : K) :=
  q^2-p^3+C a*p*q+C b*p^2+C c*q+C d*p+C e

omit [CharZero K] in
theorem initial (ef : Expansion 2 3 F) (P Q : Plane K) :
    ∃ a b c d e : K, border (F 0 P Q) = raw (border P) (border Q) a b c d e := by
  induction ef with
  | base =>
    exact ⟨0,0,0,0,0,by simp [raw]⟩
  | @sub F u v k _ hk he t ih =>
    obtain ⟨a,b,c,d,e,hh⟩ := ih
    rw [map_sub,hh,map_mul,border_C,mul_zero,pow_zero,one_mul,map_mul,map_pow,map_pow]
    have : (u = 1 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
        (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨a-t,b,c,d,e,by unfold raw; rw [map_sub]; ring⟩
    · exact ⟨a,b-t,c,d,e,by unfold raw; rw [map_sub]; ring⟩
    · exact ⟨a,b,c-t,d,e,by unfold raw; rw [map_sub]; ring⟩
    · exact ⟨a,b,c,d-t,e,by unfold raw; rw [map_sub]; ring⟩
    exact ⟨a,b,c,d,e-t,by unfold raw; rw [map_sub]; ring⟩

omit [CharZero K] in
theorem truncate (eg : Expansion 4 5 G) (hp : (border P).natDegree = 8)
    (hu : (border Q).natDegree = 10) : ∃ a b : K, ∃ E : K[X], E.natDegree ≤ 34 ∧
      border (G 0 P Q) = trial (border P) (border Q) a b + E := by
  induction eg with
  | base =>
    exact ⟨0,0,0,by simp,by simp [trial]⟩
  | @sub F u v k _ hk he t ih =>
    obtain ⟨a,b,E,hE,hh⟩ := ih
    rw [map_sub,hh,map_mul,border_C,mul_zero,pow_zero,one_mul,map_mul,map_pow,map_pow]
    by_cases hl : 8*u+10*v ≤ 34
    · refine ⟨a,b,E-C t*(border P^u*border Q^v),?_,by ring⟩
      refine (natDegree_sub_le _ _).trans (max_le hE ?_)
      apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add]
      apply natDegree_mul_le.trans
      rw [natDegree_pow,natDegree_pow,hp,hu]
      omega
    have : (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 2) := by
      have hv : v ≤ 3 := by omega
      interval_cases v <;> omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨a-t,b,E,hE,by unfold trial; rw [map_sub]; ring⟩
    exact ⟨a,b-t,E,hE,by unfold trial; rw [map_sub]; ring⟩

theorem normalize (p q : K[X]) (a b c d e : K) :
    ∃ i j s l v : K, 4*raw p q a b c d e =
      4*((q+C i*p+C j)^2-(p+C s)^3)+C l*(p+C s)+C v := by
  let i := a/2
  let j := c/2
  let s := (i^2-b)/3
  let l := d-2*i*j+3*s^2
  refine ⟨i,j,s,4*l,4*(e-j^2+s^3-l*s),?_⟩
  have ha : C a = 2*C i := by rw [show a = 2*i from by unfold i; ring,map_mul,map_ofNat]
  have hc : C c = 2*C j := by rw [show c = 2*j from by unfold j; ring,map_mul,map_ofNat]
  have hb : C b = C i^2-3*C s := by
    rw [show b = i^2-3*s from by unfold s; ring,map_sub,map_mul,map_ofNat,map_pow]
  unfold raw l
  simp only [map_mul,map_add,map_pow,map_sub,map_ofNat,ha,hb,hc]
  ring

theorem contradiction [IsAlgClosed K] (hp : p.natDegree = 8) (hq : q.natDegree = 12)
    (hu : u.natDegree = 10) (hk : k ≠ 0) (he : u = C k*raw p q a b c d e)
    (h : (trial p u s t).natDegree = 35) (hr : R.natDegree ≤ 6) (eq : q = p*L+R) :
    False := by
  obtain ⟨i,j,v,w,x,hx⟩ := normalize p q a b c d e
  have hd : L.natDegree ≤ 4 := by
    apply bound_of_mul hp (by decide)
    rw [show p*L = q-R by rw [eq,add_sub_cancel_right]]
    exact (natDegree_sub_le _ _).trans (max_le hq.le (by omega))
  have ha := gap hp (show (C v).natDegree < 8 by simp)
  have hb := gap (gap hq (show (C i*p).natDegree < 12 by
    exact natDegree_mul_le.trans_lt (by rw [natDegree_C,hp]; decide)))
    (show (C j).natDegree < 12 by simp)
  have hg : (trial (p+C v) u s t).natDegree = 35 :=
    trial_shift hp ha.le hu (r := -(C v)) (R := 0) (by simp) (by simp) (by ring)
      (by simp) hu.le h
  refine short_impossible ha hb hu (div_ne_zero hk (by norm_num : (4:K) ≠ 0))
    (l := w) (d := x) ?_ hg (R := R+C j-C v*(L+C i)) (L := L+C i) ?_ ?_
  · rw [← hx,← mul_assoc,← show C (4:K) = 4 by rw [map_ofNat],← map_mul,
      div_mul_cancel₀ _ (by norm_num),he]
  · compute_degree
    omega
  rw [eq]
  ring

theorem Halves.impossible [IsAlgClosed K] {H' : Plane K}
    (s : Halves (center a P) (center a Q) H z w) (h : Frame P Q f a b J)
    (hT : (border H').eval 0 ≠ 0) (hv : Value P (H'*Q) 8 320 35 0) : False := by
  obtain ⟨F,G,U,k,t⟩ := s.rows h
  obtain ⟨hp,hq⟩ := h.borders
  obtain ⟨hu,hd⟩ := t.degrees h
  obtain ⟨α,β,E,hE,hh⟩ := truncate t.next (P := output b P 8) hp hu
  rw [hh] at hd
  have hl := natDegree_sub_eq_left_of_natDegree_lt
    (lt_of_le_of_lt hE (by rw [hd]; decide))
  rw [hd,add_sub_cancel_right] at hl
  obtain ⟨c,d,e,i,j,he⟩ := initial t.base (output b P 8) (output b Q 12)
  obtain ⟨S,R,hR,hq'⟩ := h.remainder hT hv
  exact TwinTwelve.contradiction hp hq hu t.unit (a := c) (b := d) (c := e) (d := i) (e := j)
    (by rw [map_mul,border_C,he]; rfl) hl hR hq'

end J2.TwinTwelve
