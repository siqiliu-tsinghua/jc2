module

public import J2.TripleTrace.Half
public import J2.Cluster.Unique
public import J2.Residue.Descend

/-! # The forced half-slope split of the sixfold centre -/

@[expose] public section
noncomputable section
namespace J2.TripleTrace
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W : Plane K} {J u v w p q z : K}
    {f g : K[X]} {D c m n a b i j N : ℕ}

open Cluster Opposite

theorem six (h : Chart P Q 3 4 8 3 6)
    (hu : u ≠ 0) (hp : (border P).coeff 18 = u^3) (hq : (border Q).coeff 24 = u^4)
    (hJ : J ≠ 0) (hj : localJac 24 32 P Q = MvPolynomial.C J*x K^53)
    (hv : Value P Q 18 240 10 v) (hw : Value P (Q^3) 18 240 73 w) :
    Law J v w := by
  have hs : live 3 4 8 3 6 0 1 6 = [⟨1,2,10,5,0,[3]⟩] := by decide +kernel
  obtain ⟨H,L,t,c,s,_,ho,hl⟩ := unique_split h h.parent_index (by decide +kernel) hs (by decide)
  have hn := s.col_ne t.bp
  obtain ⟨z,hz,ht⟩ := Cluster.realize hn ho (show 3 ∈ masses L by simp [hl])
  obtain ⟨α,β,_,_,he,hf⟩ := s.powers
  have h₁ : border (focus 1 2 18 P) = C α*(col H)^3 := by
    rw [focus,t.first.border_reindex]
    change col (front _ _ _ _) = _
    rw [he,map_mul,col_C,map_pow]
  have h₂ : border (focus 1 2 24 Q) = C β*(col H)^4 := by
    rw [focus,t.second.border_reindex]
    change col (front _ _ _ _) = _
    rw [hf,map_mul,col_C,map_pow]
  have e := border_from_top hn (s.degree t.bp) h₁ ((t.first.initial_top t.bp).trans hp)
  have f := border_from_top hn (s.degree t.bp) h₂ ((t.second.initial_top t.bp).trans hq)
  have hne := mul_ne_zero (C_ne_zero.mpr hu) (GD.unit_monic hn).ne_zero
  have h₀ : (C u*GD.unitLeading (col H)).rootMultiplicity z = 3 := by
    rw [rootMultiplicity_mul hne,rootMultiplicity_C,zero_add,GD.unit_order hn,ht]
  obtain ⟨p,q,hp,hq,rfl,rfl⟩ := halves t (i := 13) (j := 91)
    (h.first.column_degree t.ap t.bp t.first) hz (by rw [e,order_pow hne,h₀])
    rfl rfl (by decide) (by decide) (by decide) (by decide) hv hw
  obtain ⟨G,hG,hg⟩ := order_factor hne z
  rw [h₀] at hG
  have hh := inward_source t.first t.second hj
  have hj' : localJac 30 40 (focus 1 2 18 P) (focus 1 2 24 Q) =
      MvPolynomial.C (2*J)*x K^65 := by
    norm_num at hh
    rw [map_mul]
    exact hh
  apply Law.twice
  refine triple (h.child t c s z ht (by decide)) e f (mul_ne_zero (by norm_num) hJ) ?_
    (i := 13) (by decide) rfl rfl (by decide +kernel) (by decide) hG hg hp hq
  exact centerFace_source hj' z

end J2.TripleTrace
