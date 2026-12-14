module

public import J2.Poles.Face
public import J2.Poles.Gather
public import J2.Residue.Two

/-! # The reversed power test with the two columns interchanged -/

@[expose] public section
noncomputable section
namespace J2.Poles.Data
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R S : Plane K} {f : Polynomial K} {J : K}
  {r s D c B γ p i j G H l N : ℕ}

theorem swap_table (h : Data r s D c B γ P Q R f J) (hm : 0 < s*B)
    (hγ : 0 < γ) (p : ℕ) : ∃ T, Table Q (P^p) T (s*B) (r*B*p) γ := by
  have hQ : MonicY Q (s*B) := by
    refine ⟨h.table.second.axis_of_level (by omega),?_⟩
    have hd : (f^s).natDegree = s*B := by rw [Polynomial.natDegree_pow,h.degree]
    rw [h.table.second.slice_corner,h.second,← hd,Polynomial.coeff_natDegree,
      (h.monic.pow s).leadingCoeff,map_one]
  apply Residue.table hQ hm hγ h.table.second
  rw [Nat.cast_mul,mul_comm (↑(r*B:ℕ):ℤ),mul_assoc]
  exact h.table.first.pow p

variable [CharZero K] [IsAlgClosed K]

theorem swap_vanish (h : Data r s D c B γ P Q R f J)
    (t : Table Q (P^p) S (s*B) (r*B*p) γ) (hm : 0 < s*B)
    (he : r*D+G = r*B*γ) (hf : s*D+H = s*B*γ)
    (hg : ((γ:ℤ)-c)*(s*B:ℕ) ≤ H) (hi : i+j+(s*B-1)*γ = r*B*p*γ)
    (ht : ((H:ℤ)+j-↑(G*p:ℕ))*(s*B:ℕ) < H) : entry S i (s*B-1) = 0 := by
  have hj := (h.table.source h.source (by have := h.bound; rw [add_mul] at this; omega)
    he hf).swap.power p
  have hp : invert γ (r*B*p) (P^p) = (invert γ (r*B) P)^p := by
    unfold invert
    rw [Nat.cast_mul,mul_comm (↑(r*B:ℕ):ℤ),mul_assoc,h.table.first.reindex_pow]
  have hr := t.reverse (j+2*H+1)
  rw [hp] at hr
  by_contra hn
  exact ht.not_ge (hr.power_global hm (Nat.lt_succ_self _) ((t.reverse_entry hi).trans_ne hn)
    hj hg)

theorem swap_silent (h : Data r s D c B γ P Q R f J)
    (hm : 0 < s*l) (hi : i+2*(s*D) < N) (hc : c*(s*l) ≤ s*D)
    (ht : (↑(s*D:ℕ)+i-(r*D*p:ℕ):ℤ)*(s*l:ℕ) < (s*D:ℕ)) (z : K) :
    Silent Q (P^p) s l N i z := by
  rintro v ⟨_,_,hr,hb,he⟩
  by_contra hn
  exact ht.not_ge (hr.power_weight hm hb hi (he.trans_ne hn)
    ((h.source.swap.power p).centered z) (by exact_mod_cast hc))

end J2.Poles.Data
