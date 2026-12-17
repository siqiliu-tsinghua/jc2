module

public import J2.Simple34.Read
public import J2.RatioMoment.Zero
public import J2.Poles.OriginSquare
public import J2.Residue.RootSum
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Path.Apply
public import J2.Poles.NestedSplit

/-! # A sevenfold orbit and a central simple root at degree 336 -/

@[expose] public section
noncomputable section
namespace J2.Simple34
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f L : K[X]} {z v J : K}

variable {r D B k : ℕ}

omit [CharZero K] in
theorem parent_degree (hr : 0 < r) (hf : f ≠ 0) (hp : border P = f^r) (hd : f.natDegree = B)
    (z : K) : Parent (center z P) r D B := by
  classical
  intro d e h₀ h
  rw [← hd,← GD.degree_sum,Finset.mul_sum]
  exact Finset.dvd_sum (fun x _ => parent_of_order hr hf hp
    (dvd_refl (f.rootMultiplicity x)) z d e h₀ h)

theorem input (h : Branch P Q H z 84 3 4 70 14 7 1 28 6 k)
    (hk : k = 8 ∨ k = 10) :
    ∃ U V : Plane K, Chart U V 3 4 28 6 k ∧ Parent U 3 28 14 ∧
      Value (U^2) (V^2) (2*(3*k)) 512 59 0 := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 4) (by decide)
    (by rcases hk with rfl|rfl <;> decide +kernel)
  obtain ⟨_,_,_,_,t,_,_⟩ := Cover.full h (γ := 8) rfl rfl
  have hv := RatioMoment.zero t (p := 2) (q := 2) (i := 59) (E := 252) (F := 336)
    (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide) 512
  exact ⟨_,_,t.chart hz (by omega),parent_degree (by decide) t.monic.ne_zero t.first t.degree _,
    RatioMoment.single t hz hl (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) hv⟩

theorem seven (h : Face 3 4 4 18 8 P Q f J) (ho : Orbits f L 7 1)
    (hl : Opposite.masses L = [1]) (hv : AtIndex (P^2) (Q^2) 48 128 5 0) : False := by
  have hL : L.natDegree ≤ 1 := by rw [← Opposite.masses_total,hl]; decide
  obtain ⟨w,hw,hh⟩ := hv.root_sum (r := 6) (m := 8) (c := 1)
    (by rw [map_pow,h.first,← pow_mul,map_one,one_mul]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  apply ho.square_nonzero hL (A := 9) (show (3:K)*J/7 ≠ 0 by simp [h.jn]) _ hw
  intro x hx
  have hz := ho.linear_order hL hx
  have ht := hh x hx
  rw [hz,map_pow,map_pow] at ht
  obtain ⟨_,_,_,u,hd,he,hdiv,_⟩ := read h hz (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 5 3) rfl (d := 7) rfl (by decide) rfl (by decide) ht
  simpa using thirds u (by simp [h.jn]) hd he hdiv

theorem eight (h : Chart P Q 3 4 28 6 8) (hp : Parent P 3 28 14)
    (hv : Value (P^2) (Q^2) (2*(3*8)) 512 59 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,c,t,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split c (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt g hm
  rw [show live 3 4 28 6 14 0 1 8 = [⟨24,7,4,18,1,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩ := hl
  rw [h₀] at ho
  obtain ⟨α,β,J,ha,_,hf⟩ := c.split_coordinates t u g
  apply seven hf ho h₁
  exact ((path.ratio hv (by decide)).next_ratio (by decide) t.ap t.bp t.first
    t.second (j := 5) (M := 128) rfl (by decide)).scale_ratio ha β

theorem seven_orbit (g : Routed P Q H z 3 4 70 14 70 14 7 1 28 6 8 ⟨70,14,[]⟩) : False := by
  obtain ⟨_,_,h,hp,hv⟩ := input g.toBranch (.inl rfl)
  exact eight h hp hv

end J2.Simple34
