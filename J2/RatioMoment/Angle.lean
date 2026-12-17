module

public import J2.PowerTrace.Split

/-! # The first unweighted quotient on a terminal angle -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f L : K[X]} {z v J : K}

variable {p q D c r s k i B a b d N : ℕ}

theorem angle (h : Face r s D c B P Q f J) (hz : f.rootMultiplicity z = k)
    (hD : D < c*k) (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hab : a.Coprime b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (he : b*D = a*k+d) (hd : 0 < d)
    (hp : 0 < p*(r*k)) (hi : b*i+a*(p*(r*k)-1) = a*(q*(s*k)))
    (hn : a*(p*(r*k))+(a*(q*(s*k))+1) ≤ b*N)
    (hv : Value ((center z P)^p) ((center z Q)^q) (p*(r*k)) N i v) :
    ∃ (A B T : K[X]) (u : K), EndForm r s k b A B u (b*J/d) ∧
      T.degree < ↑(p*(r*k):ℕ) ∧ T.coeff (p*(r*k)-1) = v*(A^p).coeff (p*(r*k)) ∧
      A^p ∣ B^q-T ∧ (k = 1 → u = eval z (derivative f)) := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz hD).forced hs hab ht
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  have hf := t.endForm h' path h.first h.second (h.centered z) hg he hd (by
    have hk := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hD)
    have hm := Nat.mul_pos (Nat.add_pos_left (Nat.zero_lt_of_lt h.left) s) hk
    rw [← add_mul,← Nat.sub_add_cancel hm,Nat.mul_add,Nat.mul_one,ht])
  obtain ⟨T,hT,hv',hdiv⟩ := (path.ratio hv hp).leading hp t.ap t.bp
    (t.first.inward_power p) (t.second.inward_power q) hi hn
    (by rw [t.first.initial_power,natDegree_pow,hf.da])
  rw [t.first.initial_power,t.second.initial_power] at hdiv
  rw [t.first.initial_power] at hv'
  refine ⟨_,_,T,_,hf,hT,hv',hdiv,?_⟩
  intro h₁
  rw [hg,h₁,pow_one,derivative_mul,derivative_sub,derivative_X,derivative_C]
  simp

end J2.RatioMoment
