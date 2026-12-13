module

public import J2.OneNinetyTwo.Ramified
public import J2.OneNinetyTwo.Satellite

/-! # Both residues of a fourfold column -/

@[expose] public section
noncomputable section
namespace J2.OneNinetyTwo
open Polynomial Residue Cluster Opposite Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
  {z a p q J v w : K} {f : Polynomial K}

theorem integral (hp : Bound (inward 3 1) P (-36)) (hq : Bound (inward 3 1) Q (-48))
    (hf : f ≠ 0) (hd : f.natDegree = 4) (hz : f.rootMultiplicity z = 3)
    (he : border (focus 3 1 12 P) = C p*f^3) (hg : border (focus 3 1 16 Q) = C q*f^4)
    (ha : a ≠ 0) (hu : (border P).coeff 12 = a^3) (ht : (border Q).coeff 16 = a^4)
    (hJ : J ≠ 0) (hj : localJac 48 64 P Q = MvPolynomial.C J*x K^106)
    (hv : Value P Q 12 300 20 v) (hw : Value Q (P^3) 16 300 83 w) :
    TwinLaw J v w := by
  have h₁ : Bound (inward ↑(3:ℕ) ↑(1:ℕ)) P (-((↑(3:ℕ):ℤ)*↑(12:ℕ))) := hp
  have h₂ : Bound (inward ↑(3:ℕ) ↑(1:ℕ)) Q (-((↑(3:ℕ):ℤ)*↑(16:ℕ))) := hq
  have hs := inward_source hp hq hj
  rw [Int.cast_one,one_mul J] at hs
  exact satellite (GD.unit_monic hf) ((GD.unit_degree hf).trans hd)
    ((GD.unit_order hf z).trans hz) ha
    (border_from_top hf hd he ((h₁.initial_top (by decide)).trans hu))
    (border_from_top hf hd hg ((h₂.initial_top (by decide)).trans ht)) hJ hs
    (hv.next (by decide) (by decide) (by decide) h₁ h₂ (by decide) (by decide))
    (hw.next_power (by decide) (by decide) (by decide) h₁ h₂ (by decide) (by decide))

theorem choices : live 3 4 16 6 4 0 1 4 = [
    ⟨3,1,4,3,3,[1]⟩,⟨3,1,4,3,1,[3]⟩,⟨3,1,4,3,0,[3,1]⟩,⟨7,2,4,5,0,[2]⟩] :=
  by decide +kernel

theorem other (h : Chart P Q 3 4 16 6 4)
    (ha : a ≠ 0) (hu : (border P).coeff 12 = a^3) (ht : (border Q).coeff 16 = a^4)
    (hJ : J ≠ 0) (hj : localJac 48 64 P Q = MvPolynomial.C J*x K^106)
    (hv : Value P Q 12 300 20 v) (hw : Value Q (P^3) 16 300 83 w) :
    v = 0 ∨ TwinLaw J v w := by
  obtain ⟨U,V,i,j,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u hlt s hm
  have hx := hv.shifts (by decide) path
  have hy := hw.power_path (by decide) path
  have hh := path.keep hj
  have hp : (border U).coeff 12 = a^3 := by rw [path.border_eq.1,hu]
  have hq : (border V).coeff 16 = a^4 := by rw [path.border_eq.2,ht]
  have hn := s.col_ne t.bp
  have hd := s.degree t.bp
  obtain ⟨p,q,_,_,hf,hg⟩ := s.powers
  have h₁ : border (focus i j 12 U) = C p*(col H)^3 := by
    rw [focus,t.first.border_reindex]
    change col (front _ _ _ _) = _
    rw [hf,map_mul,col_C,map_pow]
  have h₂ : border (focus i j 16 V) = C q*(col H)^4 := by
    rw [focus,t.second.border_reindex]
    change col (front _ _ _ _) = _
    rw [hg,map_mul,col_C,map_pow]
  rw [choices] at hl
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
  rcases hl with ⟨rfl,rfl,_,_,h₀,_⟩ | ⟨rfl,rfl,_,_,_,h₃⟩ |
    ⟨rfl,rfl,_,_,_,h₃⟩ | ⟨rfl,rfl,rfl,rfl,h₀,h₂'⟩
  · exact .inr (integral t.first t.second hn hd h₀ h₁ h₂ ha hp hq hJ hh hx hy)
  · obtain ⟨x,_,hx'⟩ := Cluster.realize hn ho (show 3 ∈ masses L by simp [h₃])
    exact .inr (integral t.first t.second hn hd hx' h₁ h₂ ha hp hq hJ hh hx hy)
  · obtain ⟨x,_,hx'⟩ := Cluster.realize hn ho (show 3 ∈ masses L by simp [h₃])
    exact .inr (integral t.first t.second hn hd hx' h₁ h₂ ha hp hq hJ hh hx hy)
  · exact .inl (ramified g t u s ho h₀ h₂' hx)

end J2.OneNinetyTwo
