module

public import J2.Triple38.Child
public import J2.GD.LinearResidue

/-! # An integral displacement followed by a terminal chart or the cubic cover -/

@[expose] public section
noncomputable section
namespace J2.Triple38
open Polynomial Residue Poles
open scoped Classical

open MomentOrder RatioMoment Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H R : Plane K} {f : K[X]} {z J v : K} {i j w d : ℕ}

variable {p q : ℕ}

theorem Child.low (h : Child P Q f J z) (hp : 0 < p) (hi : i+2*(p*3-1) < 2*(q*8))
    (hn : 2*(p*3)+2*(q*8) ≤ 128)
    (hv : AtIndex (P^p) (y K^w*Q^q) (p*9) 128 i v) : v = 0 := by
  obtain ⟨B,T,hw,rfl⟩ := hv
  by_contra he
  obtain ⟨t,k,W,Z,hk,_,ho,hu,hz,hv⟩ := hw.pole (by omega) (by omega : i < 128) he
  rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero] at ho
  have hm : f.rootMultiplicity t = 1 := by
    have : 0 < 3*f.rootMultiplicity t := Nat.pos_of_mul_pos_left (ho.symm ▸ hk)
    have := h.small t
    omega
  rw [hm] at ho
  subst k
  obtain ⟨U,V,path,_,t'⟩ := (h.chart hm (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 2 1) rfl
  obtain ⟨α,D,ha⟩ := path.carry_powers
  have hc : Carry (center t P^p) (center t Q^q) (U^p) (V^q) α D := ha p q
  rw [← map_pow,← map_pow] at hc
  exact hv (hc.early (G := y K^w) ⟨W,Z,hu,hz,rfl⟩ hk t'.ap t'.bp
    (t'.first.inward_power p) (t'.second.inward_power q) (d := 0)
    (by simp) (by simpa using hi) (by simpa using hn))

structure CubicCover (P Q U V : Plane K) : Prop where
  tie : Tie P Q 3 8 3 8 3
  child : ∃ f J z, Child U V f J z
  scale : ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧ U = MvPolynomial.C α * focus 8 3 9 P ∧
    V = MvPolynomial.C β * focus 8 3 24 Q

omit [CharZero K] [IsAlgClosed K] in
theorem CubicCover.step (h : CubicCover P Q U V) (hp : 0 < p) (q : ℕ) :
    Ramified 8 3 (p*9) (q*24) (P^p) (Q^q) (U^p) (V^q) := by
  refine ⟨by decide,by decide,by omega,h.tie.first.inward_power p,h.tie.second.inward_power q,?_⟩
  obtain ⟨α,β,ha,hb,rfl,rfl⟩ := h.scale
  exact ⟨α^p,β^q,pow_ne_zero p ha,pow_ne_zero q hb,
    by rw [map_pow,mul_pow,h.tie.first.focus_power],
    by rw [map_pow,mul_pow,h.tie.second.focus_power]⟩

theorem CubicCover.early (h : CubicCover P Q U V)
    (hp : 0 < p) (hw : w ≤ d)
    (hi : 3*i+8*(p*9-1)+2*(p*3-1) < 8*(w+q*24)+2*(q*8))
    (hn : 2*(p*3)+2*(q*8) ≤ 128)
    (ht : 8*(p*9)+(3*i+8*(p*9-1)+128) ≤ 3*384)
    (hs : 8*(p*9)+8*(w+q*24) ≤ 3*384)
    (hv : Value (P^p) (y K^d*Q^q) (p*9) 384 i v) : v = 0 := by
  by_cases he : 3*i+8*(p*9-1) < 8*(d+q*24)
  · by_cases hc : 8*(p*9)+8*(d+q*24) ≤ 3*384
    · exact delayed h.tie (by omega) le_rfl he hc hv
    have : 3*i+8*(p*9-1) < 8*(w+q*24) ∨ w < d := by omega
    rcases this with hu|hu
    · exact delayed h.tie (by omega) hw hu hs hv
    let w' := (3*i+8*(p*9-1))/8+1-q*24
    exact delayed h.tie (by omega) (show w' ≤ d by unfold w'; omega)
      (by unfold w'; omega) (by unfold w'; omega) hv
  let j := 3*i+8*(p*9-1)-8*(d+q*24)
  obtain ⟨c,hc,hv'⟩ := (h.step hp q).descend hv (j := j) (M := 128)
    (by unfold j; omega) (by omega)
  obtain ⟨_,_,_,g⟩ := h.child
  exact (mul_eq_zero.mp (g.low hp (by unfold j; omega) hn hv')).resolve_left hc

theorem resolve (h : Chart P Q 3 8 9 7 3) :
    ∃ U V, Shifts 3 8 7 3 P Q U V ∧ Chart U V 3 8 9 7 3 ∧
      (Tie U V 3 8 3 23 8 ∨ ∃ A B, CubicCover U V A B) := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,hs⟩ := h.resolve
  refine ⟨U,V,path,g,?_⟩
  rcases hs with he|⟨hlt,H,s,hm⟩
  · have hk := u.critical_eq he g.bound (by decide)
    obtain ⟨rfl,rfl⟩ := reduced_unique t.ap t.coprime (by decide : Nat.Coprime 23 8)
      (by norm_num at hk; omega)
    exact .inl t
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 9) (fun _ _ hv _ => hv) (grid_one _) (grid_one _) t u hlt s hm
  rw [show live 3 8 9 7 9 0 1 3 = [⟨8,3,3,13,0,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  obtain ⟨α,β,J,hα,hβ,hf⟩ := g.split_coordinates t u s
  obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 1 ∈ Opposite.masses L by simp [hl])
  refine .inr ⟨_,_,t,⟨_,_,x,hf,(GD.unit_order (s.col_ne t.bp) _).trans hx,?_⟩,
    α,β,hα,hβ,rfl,rfl⟩
  intro y
  by_cases hy : y = 0
  · rw [hy,ho.order_zero,h₀]; decide
  rw [ho.order hy]
  by_contra! hn
  have ht := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr
    (by omega : 0 < L.rootMultiplicity (y^3)),rfl⟩
  rw [hl,List.mem_singleton] at ht
  omega

end J2.Triple38
