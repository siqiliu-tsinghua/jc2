module

public import J2.NestedSix.Pair
public import J2.TwinTriples.Triple
public import J2.Cubic90.Five
public import J2.Residue.FirstIndex

/-! # A linear test at the conjugate triples after the half slope -/

@[expose] public section
noncomputable section
namespace J2.NestedSix
open Polynomial Residue Poles
open scoped Classical

open Cluster CommonRow
variable {K : Type*} [Field K] {P Q R U V W H L T : Plane K}
    {f g A B F : K[X]} {a b u v w z J t d : K} {i j n m l k r : ℕ}

variable [CharZero K] [IsAlgClosed K] {G : Plane K} {α β : K} {p : K[X]}

structure Twins (P Q H : Plane K) (f : K[X]) : Prop where
  base : Chart P Q 2 3 10 4 6
  tie : Tie P Q 2 3 6 1 2
  cut : Cut 2 3 10 4 6 1 2 14 7
  split : Split P Q H 2 3 6 1 2
  orbit : Orbits (GD.unitLeading (col H)) f 2 0
  mass : Opposite.masses f = [3]

theorem twins (h : Chart P Q 2 3 10 4 6) : ∃ H f, Twins P Q H f := by
  obtain ⟨H,f,t,c,s,_,o,m⟩ := unique_split h (n := 10) (fun _ _ hv _ => hv)
    (by decide +kernel) (a := 1) (b := 2) (d := 14) (e := 7) (j := 0) (l := [3])
    (by decide +kernel) (by decide)
  exact ⟨H,f,h,t,c,s,o,m⟩

theorem Twins.delay (h : Twins P Q H f) (hi : i < 18)
    (hv : AtIndex (focus 1 2 12 P) (G*focus 1 2 18 Q) 12 128 i v) : v = 0 := by
  apply h.base.after_split h.tie h.cut h.split hv (by omega)
  intro t m hm ho
  rw [← GD.unit_order (h.split.col_ne h.tie.bp)] at ho
  have ht : t ≠ 0 := by
    intro e
    rw [e,h.orbit.order_zero] at ho
    omega
  rw [h.orbit.order ht] at ho
  have he := (Opposite.masses_mem f).mpr ⟨t^2,(GD.root_mem h.orbit.ne).mpr (by omega),ho⟩
  rw [h.mass,List.mem_singleton] at he
  rw [he]
  exact .inr ⟨by decide,9,2,by decide +kernel,by decide,rfl,by omega,by decide⟩

theorem triple (g : Face 2 3 14 7 6 P Q f J) (hz : z ≠ 0) (ho : f.rootMultiplicity z = 3)
    (hv : Value (center z P) (center z (y K*Q)) 6 128 18 0) : False := by
  have h := g.chart ho (by decide)
  obtain ⟨U,V,path,h',t⟩ :=
    h.forced (by decide +kernel) (by decide : Nat.Coprime 9 2) rfl
  obtain ⟨F,hF,h₀⟩ := order_factor g.monic.ne_zero z
  rw [ho] at hF
  have form := t.endForm h' path g.first g.second (g.centered z) hF
    (d := 1) rfl (by decide) rfl
  obtain ⟨α,T,hT⟩ := path.carry
  obtain ⟨D,hD,hc,hd⟩ := hT.leading hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero,one_mul]) rfl (by decide) form.da
  rw [Minors.test_border t.ap t.bp,border_y,eval_X] at hd
  obtain ⟨L,hl,hl',hd⟩ := Cubic90.unscale hz hD (hc.trans (zero_mul _)) hd
  have hh := form.triple h₀ (by norm_num [g.jn]) hl (v := 0) (hl'.trans (zero_mul _).symm) hd
  norm_num [g.jn] at hh

theorem Twins.signal (h : Twins P Q H f) (hz : z ≠ 0) (hg : border G = C z)
    (hv : AtIndex (focus 1 2 12 P) (G*(y K*focus 1 2 18 Q)) 12 128 18 0) : False := by
  obtain ⟨α,β,J,hα,hβ,g⟩ := normalized_child h.base h.tie h.cut h.split
  have hs := hv.scale_zero hα β
  rw [mul_left_comm (MvPolynomial.C β) G,mul_left_comm (MvPolynomial.C β) (y K)] at hs
  have ht := hs.discard (i := 17) (by decide) (by decide)
    (by rw [g.first]; exact g.monic.pow _) (by rw [g.first,natDegree_pow,g.degree]) hz hg
    (by
      intro D w hd
      have hw := hd.scale (inv_ne_zero hα) (1:K)
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hα,map_one] at hw
      simp only [one_mul] at hw
      rw [← mul_assoc (y K),← mul_assoc D] at hw
      exact (mul_eq_zero.mp (h.delay (by decide) hw)).resolve_left (by simp [hα]))
  have hp := (h.tie.first.focus_character h.tie.bp (u := 1) (by decide) (by decide)).scale α
  have hq := (h.tie.second.focus_character h.tie.bp (u := 1) (by decide) (by decide)).scale β
  rw [← pow_one (y K)] at ht
  obtain ⟨w,hw,ho,hh⟩ := ht.recover_one g.first g.monic g.degree (by decide) (by decide)
    (by decide) hp (hq.weight (by decide) 1) (a := 1) (by decide) (by decide) h.orbit h.mass
  rw [pow_one] at hh
  exact triple g hw ho hh

theorem read_six (h : Chart P Q 2 3 10 4 6) (hz : z ≠ 0) (hg : border G = C z)
    (hj : j ≤ 4) (hi : i ≤ 13) (hv : Value P (y K^j*G*Q) 12 256 i v) :
    (i < 13 ∨ 2 ≤ j → v = 0) ∧ (i = 13 → j = 1 → v ≠ 0) := by
  obtain ⟨H,f,hs⟩ := twins h
  have he : zoom 1 2 (y K^j*G*Q) =
      x K^(j+18)*(zoom 1 2 G*(y K^j*focus 1 2 18 Q)) := by
    have hq := hs.tie.second
    rw [← Nat.cast_mul] at hq
    rw [map_mul,map_mul,map_pow,show zoom 1 2 (y K) = x K^1*y K from subst_y _ _,
      zoom_eq hq,mul_pow,pow_one,pow_add,focus]
    ring_nf
  rcases lt_or_ge (2*i+11) (j+18) with hu|hu
  · have hw : v = 0 := by
      by_contra hn
      have := hv.zoom_min hn (by decide) hs.tie.ap hs.tie.bp hs.tie.first
        (n := j+18) ⟨_,he⟩ (by omega)
      omega
    exact ⟨fun _ => hw,by omega⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hu
  have hm := hv.zoom_to (by decide) hs.tie.ap hs.tie.bp hs.tie.first he
    (j := k) (M := 128) (by omega) (by omega)
  constructor
  · intro hh
    rw [← mul_assoc] at hm
    exact hs.delay (by omega) hm
  intro hi hj hx
  subst v j
  rw [show k = 18 by omega,pow_one] at hm
  exact hs.signal hz (by rw [zoom_border (by decide) (by decide),hg,eval_C]) hm

end J2.NestedSix
