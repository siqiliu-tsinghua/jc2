module

public import J2.TwoFiftySix.Half
public import J2.TwoFiftySix.Quarter
public import J2.Path.SingleOrbit

/-! # Closing the two branches of the twelvefold point at degree 256 -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftySix
open Polynomial Poles Residue Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : Polynomial K}

/-- Both tests are imposed before choosing a first split. Each has
a gap of two at the unique horizontal centre. -/
theorem tests (h : Data 3 4 16 3 16 5 P Q R f J)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 4) :
    Value (center z P) (center z Q) 36 512 18 0 ∧
    Value (center z P) ((center z Q)^3) 36 512 146 0 := by
  have hn : z ≠ 0 := by rintro rfl; omega
  have hp : border P = C (1:K)*((X-C z)^36*(X-C 0)^12) := by
    rw [h.first,pair_roots h.monic h.degree hz h₀ hn,map_one,one_mul,mul_pow,← pow_mul,← pow_mul]
  have ha : AtIndex P Q 48 512 18 0 :=
    ⟨_,_,h.table.forward _,h.vanish (E := 192) (F := 256) (u := 67)
      (by decide) rfl rfl (by decide) rfl (by decide)⟩
  have hb := h.table.power_vanish (G := 192) (H := 256) (j := 579) (i := 146) (p := 3)
    (by decide) (by decide) h.toFace.source (by decide) rfl rfl (by decide) rfl (by decide) 512
  refine ⟨ha.only (k := 36) (l := 12) (by decide) (by decide) (by decide)
    one_ne_zero hn hp h.toFace.source.single (by decide) (by decide),?_⟩
  have hc := hb.only (k := 36) (l := 12) (by decide) (by decide) (by decide)
    one_ne_zero hn hp (h.toFace.source.power 3) (by decide) (by decide)
  rwa [map_pow] at hc

theorem twelve (h : Chart P Q 3 4 16 3 12) (hn : Parent P 3 16 4)
    (ha : Value P Q 36 512 18 0) (hb : Value P (Q^3) 36 512 146 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t u ht s hm
  rw [show live 3 4 16 3 4 0 1 12 =
    [⟨1,2,20,5,0,[6]⟩,⟨5,4,4,7,0,[1,1,1]⟩] by decide +kernel] at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hl
  rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩|⟨rfl,rfl,rfl,rfl,h₀,h₁⟩ <;> rw [h₀] at ho
  · exact half g t u s ho h₁ (hb.power_shifts (by decide) path)
  exact quarter g t u s ho h₁ (ha.shifts (by decide) path)

theorem second (g : Branch P Q H z 64 3 4 48 16 4 1 16 3 12) : False := by
  obtain ⟨U,V,R,J,h,_,_⟩ := Cover.full g (γ := 5) rfl rfl
  obtain ⟨hz,_⟩ := g.single_orbit (l := 5) (by decide) (by decide +kernel)
  obtain ⟨L,κ,ho,hw⟩ := g.positions
  have hc := g.corners ho hw
  rw [show (Sieve.Edge.mk 48 16 4 1 16 3 12).corners 3 4 =
    [(0,[12])] by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 4 := by
    rw [(g.column_positions ho).order_zero,← masses_total,hc.2]
    rfl
  obtain ⟨ha,hb⟩ := tests h hz h₀
  exact twelve (h.chart hz (by decide))
    (parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq h₀) _) ha hb

end J2.TwoFiftySix
