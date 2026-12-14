module

public import J2.LongSeventeen.Flat
public import J2.Seventeen.Outside.Pair
public import J2.Cover.Full
public import J2.Path.SingleOrbit

/-! # Reduction to the thirty-six plus twelve diagonal -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial Seventeen Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R G : Plane K}
    {H : K[X]} {z J : K} {M : ℕ → ℕ → K}

structure Diagonal (P Q R : Plane K) (H : K[X]) (J : K) : Prop extends
    Column 24 4 P Q R H J where
  double : ∃ t : K, t ≠ 0 ∧ H.rootMultiplicity t = 2
  frame : Frame 24 P 1 1
  origin : (Seventeen.edge 24 P 1 1).rootMultiplicity 0 = 36

/-- In the two additional directions at degree 24 the three-fifths slope
loses the nonzero leading moment, and two sevenths gives the flat pattern. -/
theorem reduce (h : Column 24 4 P Q R H J)
    (hd : ∃ t : K, t ≠ 0 ∧ H.rootMultiplicity t = 2)
    (hp : Position 24 P) : Diagonal P Q R H J := by
  obtain ⟨f,g,s,a⟩ := h.marked.site
  obtain ⟨M,t⟩ := h.moments (by decide)
  have hv := h.values t
  have hn := (hv.nonzero a).1
  have neg : FlatValues M → False := fun ⟨h₁,h₂,h₃⟩ =>
    exclude_zero h.marked a hd hv h₁ h₂ h₃
  rcases hp with hp|⟨r,ho⟩|⟨r,ho⟩|r|⟨r,ho⟩|⟨r,ho⟩|⟨_,r,ho⟩|⟨_,r,_⟩
  · exact (neg (h.boundary t (.inr rfl) hp)).elim
  · exact ⟨h,hd,r,ho⟩
  · rcases r.half (.inr rfl) h t ho (hv.below a) with ⟨c,hc,h₁,h₂⟩|ht
    · exact (hv.paired a hc h₁ h₂).elim
    exact (neg ht).elim
  · exact (neg (h.third t (.inr rfl) r)).elim
  · exact (neg (h.thirds (.inr rfl) t hn r ho)).elim
  · exact (neg (h.fifth t (.inr rfl) r ho)).elim
  · obtain ⟨u,k,hk⟩ := (t.sample 3 5 6 0).pole h r.level (by decide) (by decide)
      (by decide) (by decide) (by decide) hn
    have ht := hk.weight
    have he := (r.hit hk).1
    by_cases hu : u = 0
    · subst u
      have := r.mass ho
      omega
    have := r.orbit hu
    omega
  apply False.elim ∘ neg
  apply h.light_face t r.level (by decide) (by decide) (by decide)
  intro u
  omega

theorem diagonal (h : Branch P Q G z 90 2 3 66 24 3 1 6 2 17) :
    ∃ U V W : Plane K, ∃ L J, Diagonal U V W L J := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 3) (by decide) (by decide +kernel)
  obtain ⟨U,V,W,L,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨S,hS⟩ := g.clock
  have hc : Column 24 4 (center (z^3) U) (center (z^3) V)
      (center (z^3) W) ((GD.unitLeading (col G)).comp (X+C (z^3))) L := by
    refine ⟨g.translate (z^3),?_,?_,by decide⟩
    · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
        eval_add,eval_X,eval_C,zero_add,hz]
    intro t ht
    rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C]
    have := hS.no_resonance (t+z^3)
    have := hl (t+z^3) (by simpa using ht)
    omega
  obtain ⟨_,_,_,g₁,hp⟩ := hc.lower (.inr rfl) (by decide : 1 ≤ 4) le_rfl hc.table.first
  obtain ⟨_,_,_,g₂,hr⟩ := g₁.position (.inr rfl) (by decide) hp
  refine ⟨_,_,_,_,_,reduce g₂ ?_ hr⟩
  refine ⟨-(z^3),neg_ne_zero.mpr (pow_ne_zero 3 h.root_ne),?_⟩
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C,neg_add_cancel]
  have he := hS.no_resonance 0
  have hf := h.col_zero
  rw [GD.unit_order h.col_ne] at he ⊢
  omega

end J2.LongSeventeen
