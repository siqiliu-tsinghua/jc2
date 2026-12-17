module

public import J2.NestedSevens.Ready
public import J2.CommonRow.Compatible
public import J2.Sixfold.Shift
public import J2.Pivot.Chart

/-! # Only the three integral one-plus-six splits are compatible with index 58 -/

@[expose] public section
noncomputable section
namespace J2.NestedSevens
open Polynomial Residue Poles Cluster CommonRow Pivot

variable {K : Type*} [Field K] {P Q H T U V W : Plane K} {f g : K[X]} {J z w v : K}

structure Inner (U V : Plane K) : Prop where
  sites : ∃ a b : K, a ≠ b ∧ (border U).rootMultiplicity a = 12 ∧
    (border U).rootMultiplicity b = 2 ∧
    Chart (center a U) (center a V) 2 3 7 6 6

private theorem choices :
    ((live 2 3 14 7 7 0 1 7).filter (compatible 2 3 14 58)).all (fun x =>
      decide (x.a = 1 ∧ x.b = 1 ∧ x.d = 7 ∧ x.e = 6 ∧
        (x.zero = 6 ∨ 6 ∈ x.orders) ∧ (x.zero = 1 ∨ 1 ∈ x.orders))) = true := by
  decide +kernel

variable [CharZero K] [IsAlgClosed K]

theorem Ready.split (h : Ready P Q f J z v) (hw : f.rootMultiplicity w = 7) :
    Tie (center w P) (center w Q) 2 3 7 1 1 ∧
    Inner (move w 1 1 14 P) (move w 1 1 21 Q) := by
  have hc := h.chart hw (by decide)
  have hp : Parent (center w P) 2 14 7 := by
    exact Cluster.index (l := [7]) h.monic.ne_zero (by decide) one_ne_zero w
      (by rw [map_one,one_mul,border_center,h.first,pow_comp])
      (by intro j hj; rw [List.mem_singleton.mp hj]; exact ⟨w,hw⟩)
  have hi : Index 2 3 14 ((2+3)*14-7) P Q f 58 := h.common
  obtain ⟨U,V,H,a,b,d,e,L,path,t,s,u,r,ho,hm⟩ :=
    hi.choices hw hc hp (by decide +kernel)
  have ht := List.all_eq_true.mp choices _ hm
  simp only [decide_eq_true_eq] at ht
  obtain ⟨rfl,rfl,rfl,rfl,h₆,h₁⟩ := ht
  obtain ⟨hu,hv⟩ := Sixfold.same path s (by decide)
  subst U V
  have hr := r.col_ne s.bp
  have hl (n : ℕ) (hn : (col H).rootMultiplicity 0 = n ∨ n ∈ Opposite.masses L) :
      ∃ y : K, (col H).rootMultiplicity y = n := by
    rcases hn with hn|hn
    · exact ⟨0,hn⟩
    obtain ⟨y,_,hy⟩ := Cluster.realize hr ho hn
    exact ⟨y,hy⟩
  obtain ⟨x,hx⟩ := hl 6 h₆
  obtain ⟨y,hy⟩ := hl 1 h₁
  have hne : x ≠ y := by intro he; rw [he,hy] at hx; contradiction
  obtain ⟨_,_,⟨α,ha,hα⟩,_⟩ := r.normalized s
  have he (t : K) : (border (move w 1 1 14 P)).rootMultiplicity t =
      2*(col H).rootMultiplicity t := by
    have hh : border (move w 1 1 14 P) = C α * GD.unitLeading (col H)^2 := hα
    have hn := (GD.unit_monic hr).ne_zero
    rw [hh,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 hn)),
      rootMultiplicity_C,zero_add,order_pow hn,GD.unit_order hr]
  exact ⟨s,⟨x,y,hne,by rw [he,hx],by rw [he,hy],t.child s u r x hx (by decide)⟩⟩

end J2.NestedSevens
