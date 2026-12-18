module

public import J2.Seven360.Local
public import J2.Seven348.Triple.Reduction

/-! # Reading the proper part of a weighted sevenfold quotient -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

open Seven348.Cleared
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

theorem Grid.proper (c : Grid P Q Z s) (h : Sites b P Q f J s M) (A : K[X])
    (hs : 7*s.card = k+1) (hn : 2*b+52 ≤ n) (hi : i < 8)
    (hw : AtIndex P (vertical A*Q) (2*b) n i a) :
    ∃ G L : K[X], G.natDegree ≤ k ∧ G.coeff k = a ∧
      G = A*coeffX Z i-nodes s^7*L := by
  have := h.size
  obtain ⟨W,U,V,p⟩ := Moment.preparation (by rw [h.first]; exact h.monic.pow 2)
    (show (border P).natDegree = 2*b by rw [h.first,natDegree_pow,h.degree]) (by omega)
    (by omega : 0 < n)
  have he : x K^8 ∣ den s*(vertical A*Q)-P*(vertical A*Z) := by
    rw [mul_left_comm (den s),mul_left_comm P,← mul_sub]
    exact dvd_mul_of_dvd_right c.relation _
  obtain ⟨G,L,h₁,h₂,h₃⟩ := p.proper_at (by omega) (den_monic hs)
    (h.prepared p hn (vertical A)) he hw hi (by omega)
  rw [coeffX_sub,den,coeffX_vertical_mul,coeffX_vertical_mul] at h₃
  exact ⟨_,_,h₁,h₂,h₃⟩

theorem Grid.deficit (c : Grid P Q Z s) (h : Sites b P Q f J s M)
    (hs : s.card = 3) (hn : 2*b+52 ≤ n)
    (hw : AtIndex P Q (2*b) n 4 0) :
    ∃ G : K[X], G.natDegree ≤ 1 ∧ ∀ z ∈ s,
      entry (center z Z) 4 6 = (derivative (nodes s)).eval z^6*G.eval z := by
  obtain ⟨p,L,hp,h₀,he⟩ := c.proper h 1 (k := 20) (i := 4) (a := 0) (by omega) hn (by decide) (by simpa using hw)
  rw [one_mul] at he
  obtain ⟨B,hB⟩ := c.dvd h (i := 4) (k := 6) (by decide)
  have hh : p = nodes s^6*(B-nodes s*L) := by rw [he,hB,mul_sub,← mul_assoc,← pow_succ]
  refine ⟨B-nodes s*L,?_,?_⟩
  · have ht : p.natDegree < 20 := GD.degree_drop hp h₀ (by decide)
    by_cases hz : B-nodes s*L = 0
    · simp [hz]
    rw [hh,natDegree_mul ((nodes_monic s).pow _).ne_zero hz,natDegree_pow,nodes_degree,hs] at ht
    omega
  intro z hz
  have ht : (nodes s).eval z = 0 := by rw [nodes_split hz]; simp
  rw [lead hz hB,eval_sub,eval_mul,ht,zero_mul,sub_zero]

end J2.Seven360
