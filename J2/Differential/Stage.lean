module

public import J2.Differential.Terminal
public import J2.Cluster.Normalized
public import J2.Cluster.Unique
public import J2.Residue.Descend

/-! # The first differential at the four triple roots of the thirteen-quarters face -/

@[expose] public section
noncomputable section
namespace J2.Differential
open Polynomial Residue CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K}
    {z w J : K} {f g h : K[X]} {n : ℕ}

/-- A child at the nonzero centre `w` represents all four rotations.
The gap bound on each new row counts the other three at once. -/
theorem satellite (u : Chart (center w P) Q 3 4 4 3 3) (hw : w ≠ 0)
    (ht : x K^4 ∣ P-T^3) :
    localJac 12 4 P T ≠ 0 ∧
      ∀ {i L}, First (localJac 12 4 P T) i L → Gaps 4 L → 220 ≤ 16*i+5*L.natDegree := by
  have h₀ : Sieve.children 3 4 4 3 3 (Sieve.survives 3 4 3) = false := by decide +kernel
  have hn := end_ne u h₀ (a := 5) (b := 4) (by decide) rfl (d := 1) rfl (by decide)
    ht (by decide) (by decide)
  norm_num at hn
  refine ⟨hn,?_⟩
  intro i L hi hg
  have hh := end_order u h₀ (a := 5) (b := 4) (by decide) rfl ht (by decide) (by decide) hi
  have := hg.order_bound hw
  omega

theorem child_lift (u : Chart (center w (focus 13 4 36 P)) Q 3 4 4 3 3) (hw : w ≠ 0)
    (hp : Bound (inward 13 4) P (-468)) (ht : Bound (inward 13 4) T (-156))
    (hd : x K^41 ∣ P-T^3) (hg : g.natDegree = 12)
    (hf : border (focus 13 4 36 P) = g^3) :
    x K^4 ∣ focus 13 4 36 P-(focus 13 4 12 T)^3 := by
  apply focus_power (a := 13) (b := 4) (r := 3) (m := 12) hp ht (by decide)
    (by decide) hd (by decide) (by decide) (by decide) hg hf
  intro i L hr hdeg hgaps
  have hh := end_error u (a := 5) (b := 4) (by decide +kernel) (by decide) rfl hr
  have := hgaps.order_bound hw
  omega

theorem stage (u : Chart P Q 3 4 40 4 12) (t : Tie P Q 3 4 12 13 4)
    (v : Cut 3 4 40 4 12 13 4 4 3) (s : Split P Q H 3 4 12 13 4)
    (hw : w ≠ 0) (hm : (col H).rootMultiplicity w = 3)
    (hd : x K^41 ∣ P-T^3) :
    localJac 120 40 P T ≠ 0 ∧
      ∀ {n h}, First (localJac 120 40 P T) n h → 468 < 10*h.natTrailingDegree+3*n := by
  have ht := (starts_pow u.first hd.choose_spec (by decide) (by decide)).power_bound
    u.first u.kp u.left t.first hd (by decide) (by decide)
  obtain ⟨_,hg,⟨c,hc,hf⟩,_⟩ := s.normalized t
  obtain ⟨d,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 3)
  have hdn : d ≠ 0 := fun he => hc (by simp [he])
  rw [map_pow,← mul_pow] at hf
  have hy := u.child t v s w hm (by decide)
  have hh := child_lift hy hw t.first ht hd (by rw [natDegree_C_mul hdn,hg]) hf
  obtain ⟨hne,hr⟩ := satellite hy hw hh
  refine ⟨focus_ne t.first ht (by decide) (by decide) hne,?_⟩
  intro n h hn
  obtain ⟨i,L,hi,h₁,h₂,hgap⟩ :=
    focus_bracket t.first ht t.coprime t.bp u.kp hn (A := 12) (B := 4) (by decide) (by decide)
  have := hr hi hgap
  omega

structure Heavy (P : Plane K) (z : K) : Prop where
  lift : ∀ {i : ℕ} {L : K[X]}, PowerRow 3 P i L → i ≤ 40 → 24 ≤ L.rootMultiplicity z
  detect : ∀ {T : Plane K}, x K^41 ∣ P-T^3 → localJac 120 40 P T ≠ 0 ∧
    ∀ {n h}, First (localJac 120 40 P T) n h → 468 < 10*h.rootMultiplicity z+3*n

open Opposite

theorem heavy (h : Chart (center z P) Q 3 4 40 4 12) : Heavy P z := by
  obtain ⟨U,V,a,b,d,e,path,u,t,v,he|⟨ht,H,s,hm⟩⟩ := h.resolve
  · exact absurd (u.gridEnd t v he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split u (transfer h.parent_index path.border_eq.1)
    (grid_one _) (grid_one _) t v ht s hm
  rw [show live 3 4 40 4 12 0 1 12 = [⟨13,4,4,3,0,[3]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,_,h₁⟩ := hl
  obtain ⟨w,hw,h₂⟩ := realize (s.col_ne t.bp) ho (show 3 ∈ masses L by simp [h₁])
  constructor
  · intro i G hr hi
    have := hr.order u.left u.kp path u.first t.first t.bp
    omega
  intro T hd
  obtain ⟨p,hp,rfl⟩ := arc path
  obtain ⟨hne,hg⟩ := stage u t v s hw h₂ (at_arc_power hd p)
  refine ⟨fun hz => hne (translate_zero p hz),?_⟩
  intro n g hs
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact hg (at_arc hp hs)

end J2.Differential
