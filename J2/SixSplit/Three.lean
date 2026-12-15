module

public import J2.SixSplit.Cubic
public import J2.Cluster.Normalized
public import J2.Poles.Factors
public import J2.Residue.Descend

/-! # Summing the three simple residues in a conjugate triple -/

@[expose] public section
noncomputable section
namespace J2.SixSplit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W : Plane K} {J u v w p q z : K}
    {f g : K[X]} {D c m n a b i j N : ℕ}
    {α β δ b₀ t : K} {L : K[X]}

omit [IsAlgClosed K] in
theorem nonzero (hm : f.Monic) (hd : f.natDegree = 3)
    (h₀ : f.rootMultiplicity 0 = 1) (hz : z ≠ 0)
    (h₁ : f.rootMultiplicity z = 1) (h₂ : f.rootMultiplicity (-z) = 1)
    (hJ : J ≠ 0) (ha : α ≠ 0) (hs : u+v+w = 0)
    (e₀ : 36*u*β^2*(eval 0 (derivative f))^2 = 7*(3*J/2)*α^2)
    (e₁ : 36*v*β^2*(eval z (derivative f))^2 = 7*(3*J/2)*α^2)
    (e₂ : 36*w*β^2*(eval (-z) (derivative f))^2 = 7*(3*J/2)*α^2) : False := by
  obtain ⟨l,_,_,hf⟩ := Poles.three_roots hm hd h₀ h₁ hz
  have he := (rootMultiplicity_pos hm.ne_zero).mp (by rw [h₂]; decide : 0 < f.rootMultiplicity (-z))
  have hl : -z = l := by
    simpa [IsRoot,hf,sub_eq_zero,neg_ne_self.mpr hz,hz] using he
  subst l
  simp [hf,derivative_mul] at e₀ e₁ e₂
  apply (mul_ne_zero hJ (pow_ne_zero 2 ha))
  linear_combination (-4*e₀-e₁-e₂+144*β^2*z^4*hs)/63

open Opposite

theorem three (h : Chart P Q 3 4 18 9 3) (hv : Value Q (P^3) 12 400 95 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 3 4 18 9 3 0 1 3 = [⟨11,2,3,7,1,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  let f := GD.unitLeading (col H)
  obtain ⟨fm,fd,⟨α,ha,hp⟩,β,hb,hq⟩ := s.normalized t
  obtain ⟨z,hz,hw⟩ := Cluster.realize (s.col_ne t.bp) ho (show 1 ∈ masses L by simp [hl])
  have h₁ : f.rootMultiplicity z = 1 := (GD.unit_order (s.col_ne t.bp) z).trans hw
  have h₂ : f.rootMultiplicity (-z) = 1 := by
    rw [ho.order (neg_ne_zero.mpr hz),neg_sq,← ho.order hz,h₁]
  have hf : f.rootMultiplicity 0 = 1 := (GD.unit_order (s.col_ne t.bp) 0).trans h₀
  have ht := (hv.power_path (by decide) path).next_power (by decide) t.ap t.bp t.first t.second
    (j := 14) (M := 160) rfl (by decide)
  obtain ⟨J,hJ,hj⟩ := Cluster.source g t c
  obtain ⟨v,hs,hv'⟩ := ht.all_roots (f := f) (xs := [0,z,-z]) hq hb fm fd
    (by decide) (by decide) (by decide) (by simp [hz,Ne.symm hz,(neg_ne_self.mpr hz).symm])
    (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> omega) (by simp [hf,h₁,h₂])
  have he (x : K) (hx : x ∈ [0,z,-z]) (ho : f.rootMultiplicity x = 1) :
      36*v x*β^2*(eval x (derivative f))^2 = 7*(3*J/2)*α^2 := by
    have hu := hv' x hx
    rw [ho,map_pow] at hu
    exact simple (g.child t c s x (by rw [← GD.unit_order (s.col_ne t.bp)]; exact ho) (by decide))
      hp hq hj ho (by decide) hu
  exact nonzero fm fd hf hz h₁ h₂ hJ ha (by simpa [add_assoc] using hs)
    (he 0 (by simp) hf) (he z (by simp) h₁) (he (-z) (by simp) h₂)

end J2.SixSplit
