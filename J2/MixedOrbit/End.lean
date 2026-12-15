module

public import J2.MixedOrbit.Radical
public import J2.MixedOrbit.Vanishing

/-! # Exclusion of the mixed pair of fourfold centres -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

open J2.Dense OuterFour.Encoded
namespace Data

variable {K : Type*} [Field K] {E : Term.Env K} {s : Family K}

theorem slot_zero {p : K[X]} {n d : ℕ} (hv : View E (.slots n d) p)
    (hd : n+d < 512) (hz : ∀ i ≤ d, E.z (n+i) = 0) : p = 0 := by
  ext i
  rw [← hv i,Sequence.slots,coeff_zero]
  split
  next hi => rw [Term.eval_input E (by omega),hz i hi]
  rw [Term.eval_ofNat,Nat.cast_zero]

theorem pair_zero (h : Term.Holds E freeVars) : Term.Holds E pairs := by
  simp only [freeVars,Term.holds_cons,Term.holds_nil,and_true] at h
  simp only [pairs,Term.holds_cons,Term.holds_nil,Term.eval_mul,h.1,h.2.1,h.2.2.1,h.2.2.2,
    zero_mul,and_self]

variable [CharP K 61]

theorem distinct {x : K} (hx : val x modulus = 0) : val x mu ≠ 0 ∧ val x mu ≠ 1 := by
  have h := (simple hx).2.1
  constructor
  · intro he
    rw [he] at h
    norm_num [Check.Horner.val,ninth] at h
    exact CubicOrbit.nat_ne (K := K) (i := 1048576) (by decide) (by simpa using h)
  intro he
  rw [he] at h
  norm_num [Check.Horner.val,ninth] at h
  exact CubicOrbit.nat_ne (K := K) (i := 2261) (by decide) (by simpa using h)

theorem Assigned.collapse (a : Assigned E s) (hx : val E.x modulus = 0) (g : Candidate E.x s) :
    s.Vanish := by
  have h := parameters hx (a.forms_eq hx g)
  have hl (i : ℕ) (hi : i < 23) : E.z i = 0 :=
    (recover hx (a.linear g) i hi).trans (h.dot_eq _)
  have hq (i : ℕ) (hi : i < 13) : E.z (48+i) = 0 :=
    ((recover_quad hx (a.quadratic hx g)).1 i hi).trans ((pair_zero h).dot_eq _)
  have hb := a.b.symm.trans (hl 8 (by decide))
  have hd := a.d.symm.trans (hl 9 (by decide))
  have hk := a.k.symm.trans (hl 19 (by decide))
  have hb' := a.bi.symm.trans (hl 20 (by decide))
  have hd' := a.di.symm.trans (hl 21 (by decide))
  have hk' := a.ki.symm.trans (hl 22 (by decide))
  have ht := sq_eq_zero_iff.mp (a.time.symm.trans (hq 12 (by decide)))
  have hu := slot_zero a.u (by decide) (fun i hi => hl _ (by omega))
  have hn := slot_zero a.n (by decide) (fun i hi => hl _ (by omega))
  have hv := slot_zero a.v (by decide) (fun i hi => hq i (by omega))
  have hq' : s.quad (val E.x mu) = 0 := by rw [Family.quad,hv,mul_zero]
  obtain ⟨h₀,h₁⟩ := distinct hx
  refine ⟨hb,hd,hk,hb',hd',hk',ht,hu,hn,hv,second_zero h₀ g.basic.dm ?_,?_⟩
  · simpa only [hu,hq'] using g.basic.two
  have ho := g.outer
  have hi := g.inner
  unfold ChartAt at ho hi
  rw [hb,hd,hk,hu,hq'] at ho
  rw [hb',hd',hk',hu,hq'] at hi
  have hc := cubic_zero h₀ h₁ (by simpa [Physical.tail,hu] using g.tail)
    g.simple (shallow ho) (shallow hi)
  refine ⟨hc,third_zero (z := val E.x mu) g.dn ?_⟩
  simpa only [hu,hq',hc] using g.third

theorem collapse {x : K} (hx : val x modulus = 0) (g : Candidate x s) : s.Vanish :=
  (assigned g).collapse hx g

end Data

theorem impossible {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {H f u v h : K[X]} {t J : K} (g : Problem 4 H f u v h t J) : False := by
  obtain ⟨z,o,i,s,hz,hs,hk⟩ := equations g
  obtain ⟨O,hO⟩ := Good.over_prime K (by decide : Nat.Prime 61)
  obtain ⟨x,S,hx,gs,hn⟩ := specialize (O := O) hz hs hk
  exact hn (Data.collapse hx gs)

end J2.MixedOrbit
