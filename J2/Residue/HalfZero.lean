module

public import J2.Poles.Factors
public import J2.Cluster.Normalized
public import J2.Residue.ConjugatePair

/-! # Residues under a half-integral split into conjugate children -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Poles Residue Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {L : Polynomial K} {r s D c l d e a p N i M j : ℕ}

/-- On a split into two conjugate points, an odd index in the new grid
makes the residues equal. Their zero sum passes to either child. -/
theorem Chart.half_zero (h : Chart P Q r s D c (l+l))
    (t : Tie P Q r s (l+l) a 2) (u : Cut r s D c (l+l) a 2 d e)
    (g : Split P Q H r s (l+l) a 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 0) (hl : masses L = [l])
    (hv : Value P (Q^p) (r*(l+l)) N i 0) (ht : d < e*l)
    (ha : 2 ∣ a+1) (hj : j ≡ 1 [MOD 2]) (hi : j < M)
    (he : j+a*(s*(l+l)*p) = 2*i+a*(r*(l+l)-1))
    (hn : a*(r*(l+l))+(a*(s*(l+l)*p)+M) ≤ 2*N) :
    ∃ U V : Plane K, Chart U V r s d e l ∧ Value U (V^p) (r*l) M j 0 := by
  have hm : 0 < r*l := Nat.mul_pos h.rp (Nat.pos_of_mul_pos_left (Nat.zero_le d |>.trans_lt ht))
  obtain ⟨z,hz,hz'⟩ := Cluster.realize (g.col_ne t.bp) ho (show l ∈ masses L by simp [hl])
  obtain ⟨hf,hd,⟨α,hα,hp⟩,_⟩ := g.normalized t
  have hw := (GD.unit_order (g.col_ne t.bp) z).trans hz'
  have hw' : (GD.unitLeading (col H)).rootMultiplicity (-z) = l := by
    rw [ho.order (neg_ne_zero.mpr hz),neg_sq,← ho.order hz,hw]
  have hh := pair_roots hf hd hw hw' (neg_ne_self.mpr hz).symm
  rw [hh,mul_pow,← pow_mul,← pow_mul,mul_comm l r] at hp
  have hx := hv.next_power (Nat.mul_pos h.rp h.kp) t.ap t.bp t.second t.first he hn
  have hp' := t.first.focus_character_of_dvd (u := 1) (E := 0) t.bp ha
    ⟨a*r*l,by ring⟩
  have hq' := t.second.focus_character_of_dvd (u := 1) (E := 0) t.bp ha
    ⟨a*s*l,by ring⟩
  have hy : AtIndex (focus a 2 (r*(l+l)) P) ((focus a 2 (s*(l+l)) Q)^p) (r*l+r*l) M j 0 :=
    by rw [← mul_add]; exact hx
  have hz'' := hy.conjugate_zero hm hi hα hz hp hp' (hq'.pow p) (by simpa using hj)
  rw [map_pow] at hz''
  exact ⟨_,_,h.child t u g z hz' ht,hz''⟩

end J2
