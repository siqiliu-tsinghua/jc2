module

public import J2.Poles.NestedSplit
public import J2.Residue.ChildDelay
public import J2.Residue.ScaleZero
public import J2.Residue.Select
public import J2.Poles.Angle
public import J2.Minors.AtNode

/-! # A triple child at the first integral opening of a quadruple root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Four
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j q : ℕ}

structure Step (P Q U V H : Plane K) (w : K) : Prop where
  path : Shifts 2 3 10 4 P Q U V
  base : Chart U V 2 3 26 10 4
  tie : Tie U V 2 3 4 3 1
  cut : Cut 2 3 26 10 4 3 1 14 7
  split : Split U V H 2 3 4 3 1
  order : (col H).rootMultiplicity w = 3

theorem resolve (h : Chart P Q 2 3 26 10 4) :
    ∃ U V H w, Step P Q U V H w := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index
    (grid_one _) (grid_one _) t c hlt s hm
  have ht : live 2 3 26 10 4 0 1 4 =
      [⟨3,1,14,7,3,[1]⟩,⟨3,1,14,7,1,[3]⟩,⟨3,1,14,7,0,[3,1]⟩] := by decide +kernel
  simp only [ht,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  have hh := s.col_ne t.bp
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,_⟩ | ⟨rfl,rfl,rfl,rfl,_,hl⟩ |
    ⟨rfl,rfl,rfl,rfl,_,hl⟩
  · exact ⟨U,V,H,0,path,g,t,c,s,h₀⟩
  all_goals
    obtain ⟨w,_,hw⟩ := Cluster.realize hh ho (show 3 ∈ Opposite.masses L by simp [hl])
    exact ⟨U,V,H,w,path,g,t,c,s,hw⟩

theorem Step.delay (h : Step P Q U V H z) (hi : i < 18)
    (hv : AtIndex (focus 3 1 8 U) (G*focus 3 1 12 V) 8 128 i v) : v = 0 := by
  apply h.base.after_split h.tie h.cut h.split hv (by omega)
  intro t m hm ho
  by_cases hz : t = z
  · subst t
    rw [h.order] at ho
    subst m
    exact .inr ⟨by decide,9,2,by decide +kernel,by decide,rfl,by omega,by decide⟩
  have hx := Cover.two_orders (h.split.col_ne h.tie.bp) hz
  rw [ho,h.order,h.split.degree h.tie.bp] at hx
  obtain rfl : m = 1 := by omega
  exact .inl ⟨by decide,by omega⟩

theorem Step.early (h : Step P Q U V H z) (hi : i ≤ 33) (hq : i ≤ q+32)
    (hv : Value P (y K^q*Q) 8 256 i v) : v = 0 := by
  have path : Shifts 2 3 10 4 (center 0 P) (center 0 Q) U V := by
    simpa [center] using h.path
  have hw : Value (center 0 P) (center 0 (y K^q*Q)) 8 256 i v := by
    simpa [center] using hv
  obtain ⟨α,T,ht⟩ := path.carry
  obtain ⟨W,hW⟩ : x K^(i-32) ∣ test 3 1 0 α (zoom 3 1 T) (y K^q) := by
    by_cases he : i ≤ 32
    · simp [Nat.sub_eq_zero_of_le he]
    rw [show i-32 = 1 by omega,pow_one]
    apply x_dvd
    rw [Minors.test_border (by decide) (by decide)]
    simp [show q ≠ 0 by omega]
  by_cases he : i < 15
  · exact ht.early hw (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
      ⟨W,hW⟩ (by omega) (by omega)
  exact h.delay (i := i-15-(i-32)) (G := W) (by omega)
    (ht.descend hw (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second hW
      (by omega) (by omega))

theorem Step.signal (h : Step P Q U V H z) (hv : Value P Q 8 256 33 0) : False := by
  obtain ⟨α,β,J,ha,_,hf⟩ := normalized_child h.base h.tie h.cut h.split
  have ht := (hv.shifts (by decide) h.path).next (by decide) h.tie.ap h.tie.bp
    h.tie.first h.tie.second (j := 18) (M := 128) rfl (by decide)
  have hw : AtIndex (focus 3 1 8 U) (focus 3 1 12 V) 8 128 18 0 := ht
  obtain ⟨B,R,hr,he⟩ := hw.scale_zero ha β
  have hb := hr.border_of_degree (by decide) (hf.monic.pow 2)
    (by rw [natDegree_pow,hf.degree]) one_ne_zero (by rw [map_one,one_mul,hf.first])
  have hn := h.split.col_ne h.tie.bp
  have hz := (GD.unit_order hn _).trans h.order
  have hh := hr.select (show (border B).rootMultiplicity z = 6 by
    rw [hb,order_pow hf.monic.ne_zero,hz]) (by decide) (by decide)
    (i := 18) (by decide) hf.source (by
      intro w hne _
      have hx := Cover.two_orders hf.monic.ne_zero hne
      rw [hz,hf.degree] at hx
      rw [hb,order_pow hf.monic.ne_zero]
      constructor <;> omega)
  rw [he] at hh
  obtain ⟨F,hF,hu⟩ := order_factor hf.monic.ne_zero z
  rw [hz] at hF
  obtain ⟨A,B,R,form,hd,hr,hdiv⟩ := (hf.chart hz (by decide)).contribution
    hf.first hf.second (hf.centered _) (a := 9) (b := 2) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hh
  have he := form.triple hu (by norm_num [hf.jn]) hd hr hdiv
  norm_num [hf.jn] at he

end J2.ThreeNinetyOne.Four
