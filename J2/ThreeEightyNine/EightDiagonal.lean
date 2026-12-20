module

public import J2.ThreeEightyNine.EightEdge

/-! # A geometric progression along the first possible diagonal -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

namespace Three

omit [CharZero K] [IsAlgClosed K] in
theorem reflect (g : Three P Q R T f J p n) {l j r : ℕ} (hj : p*r ≤ j+1)
    (hl : 66-6*p+l+p*r = p*387+j+1) (N : ℕ) :
    ∃ H : K[X], Read (reindex (dir p 1) 66 1 P)
        (y K^j*zoom (p*4-1) p (invert 4 99 Q)) (reindex (dir p 1) 66 1 P) 66 N H ∧
      H.coeff l = entry (T j) (3+r) 65 := by
  have hp := g.split.pos
  have ht : Residue.Table P Q R 66 99 4 := g.table
  let a := p*4-1
  let d := 4*j+133-r
  have ha : a+1 = p*4 := by unfold a; omega
  have hd : 3+r+d+65*4 = (j+99)*4 := by
    have := Nat.le_mul_of_pos_left r hp
    unfold d
    omega
  have he : l+a*j = p*d+a*65 := by
    rcases g.remaining with ⟨rfl,_⟩|⟨rfl,_⟩ <;> unfold a <;> omega
  have h := g.rows j
  have hw := h.tilt (b := p) (a := 1) (by simpa using g.split.level) ha (a*j+N)
  rw [ht.invert_moment,map_mul,map_pow,show zoom a p (y K) = x K^a*y K from subst_y _ _,
    mul_pow,← pow_mul,mul_assoc,Nat.cast_one,mul_one] at hw
  obtain ⟨W,hW,hW'⟩ := hw.unpad
  refine ⟨slice W 65,⟨W,hW,rfl⟩,?_⟩
  rw [slice_coeff,← entry_pad W l 65 (a*j),← hW',he,entry_zoom a hp,h.reverse_entry hd]

theorem geometric_of (g : Three P Q R T f J p n) {A : K}
    (ha : ∀ z : K, z ≠ 0 → 66-6*p ≤ 3*(faceCol (dir p 1) 66 P).rootMultiplicity z → z^p = A) :
    ∀ r : ℕ, entry (T (p*(r+1)+2)) (3+(r+1)) 65 = A * entry (T (p*r+2)) (3+r) 65 := by
  intro r
  let l := p*387+3-(66-6*p)
  let N := l+2*(66-6*p)+1
  have hp := g.split.pos
  have ht : 66-6*p+l = p*387+3 := by unfold l; omega
  obtain ⟨H,hH,he⟩ := g.reflect (l:=l) (j:=p*r+2) (r:=r) (by omega) (by omega) N
  obtain ⟨D,hD,hd⟩ := g.reflect (l:=l) (j:=p*(r+1)+2) (r:=r+1) (by omega) (by omega) N
  obtain ⟨S,hS,hS'⟩ := hD.add (hH.scale (-A))
  let G := y K^(p*r+2)*(y K^p+MvPolynomial.C (-A))
  have hh : y K^(p*(r+1)+2)*zoom (p*4-1) p (invert 4 99 Q) +
      MvPolynomial.C (-A)*(y K^(p*r+2)*zoom (p*4-1) p (invert 4 99 Q)) =
      G*zoom (p*4-1) p (invert 4 99 Q) := by
    unfold G
    rw [show p*(r+1)+2 = (p*r+2)+p by ring,pow_add]
    ring
  rw [hh] at hS
  have hv : entry S l 65 = 0 := by
    apply g.edge_vanish hS (show l+2*(66-6*p) < N from Nat.lt_succ_self _) ht
    · simp [G]
    · unfold G
      rw [map_mul,map_pow,show zoom 1 1 (y K) = x K^1*y K from subst_y _ _,pow_one,mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
    · intro z hz h
      simp [G,ha z hz h]
  rw [← slice_coeff,show 65 = 66-1 by decide,hS',coeff_add,coeff_C_mul,he,hd,neg_mul,
    ← sub_eq_add_neg] at hv
  exact sub_eq_zero.mp hv

theorem geometric (g : Three P Q R T f J p n) :
    ∃ A ≠ (0:K), ∀ r : ℕ,
      entry (T (p*(r+1)+2)) (3+(r+1)) 65 = A * entry (T (p*r+2)) (3+r) 65 := by
  obtain ⟨A,hA,ha⟩ := g.orbit
  exact ⟨A,hA,g.geometric_of ha⟩

end Three

end J2.ThreeEightyNine.Eights
