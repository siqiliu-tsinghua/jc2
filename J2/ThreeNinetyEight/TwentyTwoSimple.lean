module

public import J2.ThreeNinetyEight.TwentyTwoQuiet
import J2.Poles.OriginSquare
import J2.Poles.IntegralSimple
import J2.Poles.NestedSplit
import J2.Residue.ScaleZero
import J2.Poles.GroupMoments

/-! # The six simple children on the seventeen-fifths split at index thirty-three -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.TwentyTwo
open Polynomial Residue Poles MomentOrder CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L A B : K[X]} {i j k m n l p q d e r : ℕ}

open scoped Classical

structure Simple (P Q : Plane K) (z : K) (U V H : Plane K) (L : K[X]) : Prop extends
    Fork P Q z 6 17 5 8 28 U V H where
  orbit : Orbits (GD.unitLeading (col H)) L 5 1
  linear : L.natDegree ≤ 1

theorem simple (h : Scene P Q f J 33) (hz : f.rootMultiplicity z = 6) :
    ∃ U V H L, Simple P Q z U V H L := by
  obtain ⟨U,V,H,p,q,d,e,L,path,c,t,u,sp,ho,hl⟩ := choices h.toExterior h.sizes hz (.inr rfl)
  rw [show (live 2 3 22 9 2 0 1 6).filter (compatible 2 3 22 33) =
    [⟨17,5,8,28,1,[1]⟩] by decide +kernel,List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hL⟩ := hl
  rw [h₀] at ho
  exact ⟨U,V,H,L,⟨path,c,t,u,sp⟩,ho,by rw [← Opposite.masses_total,hL]; decide⟩

theorem simple_value (h : Face 2 3 8 28 6 P Q f J) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z P) (center z Q) 2 256 6 v) :
    12*v^2*((derivative f).eval z)^3 = J/5 := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 3 1) rfl
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  have he := t.endForm h' path h.first h.second (h.centered z) hg (d := 5) rfl (by decide) rfl
  obtain ⟨R,hR,hr,hd⟩ := (hv.shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second rfl (by decide) he.da
  have heval : (derivative f).eval z = g.eval z := by rw [hg,pow_one]; simp [derivative_mul]
  rw [heval]
  simpa using he.simple_integral hR hr hd

theorem Simple.early (g : Simple P Q z U V H L) (hi : i < 25+j) (hi' : i ≤ 25)
    (hv : Value U (y K^j*V) 12 512 i v) : v = 0 := by
  by_contra hn
  have hl := width g.tie hv (by decide) hn (l := min j 1) (by omega) (by omega)
  obtain rfl : j = 0 := by omega
  obtain rfl : i = 24 := by omega
  have hh := descend g.tie hv (by decide) (by decide) (n := 1) rfl
  obtain ⟨B,R,hr,he,ho⟩ := g.order hh
  obtain ⟨w,l,T,S,hl,_,ha,_,hT,hS,h₀⟩ :=
    hr.local_pole (by decide) (by decide : 1 < 256) (he.trans_ne hn)
  rw [ho] at ha
  have hm := g.orbit.linear_order g.linear
    ((rootMultiplicity_pos g.orbit.full_ne).mp (by omega : 0 < (GD.unitLeading (col H)).rootMultiplicity w))
  rw [hm] at ha
  rw [← ha] at hT hS h₀
  exact h₀ (weight_early (i := 1) (G := y K^0) (N := 256)
    (g.child hm (by decide)) (by decide +kernel)
    (by decide : Nat.Coprime 3 1) rfl (by omega) (by decide) ⟨T,S,hT,hS,rfl⟩)

theorem Simple.conflict (g : Simple P Q z U V H L) (hv : Value U (y K^0*V) 12 512 25 0) :
    False := by
  have hh := descend g.tie hv (by decide) (by decide) (n := 6) rfl
  rw [pow_zero,one_mul] at hh
  obtain ⟨a,b,J,ha,_,h⟩ := normalized_child g.chart g.tie g.cut g.split
  obtain ⟨u,hu,hw⟩ := (hh.scale_zero ha b).root_sum (r := 2) (m := 6) (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  apply g.orbit.square_nonzero g.linear (A := 12) (show J/5 ≠ 0 by simp [h.jn]) _ hu
  intro t ht
  have hr := g.orbit.linear_order g.linear ht
  have hx := hw t ht
  rw [hr] at hx
  exact simple_value h hr hx

theorem quiet33 (h : Scene P Q f J 33) (hi : i ≤ 25) : Quiet P Q 512 i := by
  apply h.quiet (by omega)
  intro l hl past
  apply h.sparse_six (by omega) (width := l-24) (by omega)
  · intro _ _ h₃
    contradiction
  intro z hz j v hj hv
  obtain ⟨U,V,H,L,g⟩ := simple h hz
  exact g.early (by omega) (by omega) (h.move hz (by decide) past g.path hv)

theorem no33 (h : Scene P Q f J 33) (hz : f.rootMultiplicity z = 6) : False := by
  obtain ⟨U,V,H,L,g⟩ := simple h hz
  exact g.conflict (h.read hz (by decide) g.path (fun _ hi => quiet33 h hi) 0)

end J2.ThreeNinetyEight.TwentyTwo
