module

public import J2.Split360.Obstruction
public import J2.Split360.Contradiction

/-! # Exclusion of the 35 + 35 + 5 face -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

theorem track16 (g : Routed P Q H z 3 4 75 15 35 15 5 2 5 3 7 ⟨35,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨b,e,u,v,J,d⟩ := board h g.centered
  obtain ⟨L,A,s⟩ := d.numerators
  obtain ⟨⟨F,hf⟩,G,hg⟩ := constraints d.chart d.left d.right d.distinct s
  obtain ⟨_,ht⟩ := d.chart.clock
  obtain ⟨U,hu⟩ := clock_op ht d.left d.right d.distinct
  apply contradiction (L:=L.comp (X+C e)) (H:=A.comp (X+C e))
    (F:=F.comp (X+C e)) (G:=G.comp (X+C e)) _ _ _ _ _ _ _ hu
  · rw [← move_pair,natDegree_comp,natDegree_X_add_C,mul_one,pair,
      monic_X.natDegree_mul (monic_X_sub_C _),natDegree_X,natDegree_X_sub_C]
  · rw [natDegree_comp,natDegree_X_add_C,mul_one]
    exact s.small
  · rw [natDegree_comp,natDegree_X_add_C,mul_one]
    exact s.square
  · have hh : (pair b).comp (X+C e) ∣ (21*A-L^2).comp (X+C e) :=
      map_dvd (compRingHom (X+C e)) s.relation
    rwa [move_pair,sub_comp,mul_comp,ofNat_comp,pow_comp] at hh
  · simpa [coeff_zero_eq_eval_zero,eval_comp] using s.simple
  · rw [move_op]
    simp only [map_one,one_mul,map_ofNat,hf]
  rw [move_op]
  simp only [map_one,one_mul,map_zero,zero_mul,zero_sub,map_ofNat,hg]

end J2.Split360
