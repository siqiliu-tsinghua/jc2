module

public import J2.Orbit360.Integral
public import J2.Orbit360.Fifth

/-! # The two kinds of genuine split for the sixfold orbit -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K] [IsAlgClosed K]
open Opposite

theorem Mother.sextic (h : Mother 6 P Q f J z)
    (hp : Level (dir 1 1) P 54) (hq : Level (dir 1 1) Q 72) : False := by
  have h₁ := h.chart (h.heavy z rfl) (by decide)
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h₁.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer (h.index z) path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  have ht : live 3 4 18 7 2 0 1 6 =
      [⟨1,1,12,6,3,[3]⟩,⟨1,1,12,6,0,[3,3]⟩,⟨14,5,6,21,1,[1]⟩] := by decide +kernel
  simp only [ht,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  have hh := s.col_ne t.bp
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ | ⟨rfl,rfl,rfl,rfl,_,hl⟩ |
    ⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    obtain ⟨x,hx,hr⟩ := Cluster.realize hh ho (show 3 ∈ masses L by simp [hl])
    exact integral h hp hq g t c s hx hr h₀
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    obtain ⟨x,y,he,hx,hy⟩ := Sixfold.pair hh ho hl
    exact integral h hp hq g t c s he hx hy
  obtain ⟨x,hx,hr⟩ := Cluster.realize hh ho (show 1 ∈ masses L by simp [hl])
  have hv := h.vanish hp hq (DoubleSix.WeightTest.const (1:K))
    (p := 1) (q := 1) (i := 21) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by intro hh; contradiction)
  rw [pow_one,pow_one,map_one,one_mul] at hv
  refine fifth g t c s h₀ hx ?_ (hv.shifts (by decide) path)
  intro u hu
  have hn : u ≠ 0 := by intro h; exact pow_ne_zero _ hx (hu.symm.trans (by simp [h]))
  rw [← GD.unit_order hh,ho.order hn,hu,← ho.order hx,GD.unit_order hh,hr]

theorem track81 (g : Routed P Q H z 3 4 72 18 72 18 9 2 18 7 6 ⟨72,18,[]⟩) : False := by
  obtain ⟨U,V,J,t,h,hp,hq⟩ := input g (by decide)
  exact h.sextic hp hq

end J2.Orbit360
