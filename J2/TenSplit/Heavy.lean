module

public import J2.Differential.Terminal
public import J2.Cluster.Normalized
public import J2.Cluster.Unique
public import J2.Residue.Descend
public import J2.CommonRow.Index

/-! # The pair of quintuple children determines the index and the differential order -/

@[expose] public section
noncomputable section
namespace J2.TenSplit
open Polynomial Residue Poles Cluster CommonRow Differential

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K}
    {z w J : K} {f g h : K[X]} {n : ℕ}

theorem satellite (u : Chart (center w P) Q 3 5 2 3 5) (hw : w ≠ 0)
    (ht : x K^2 ∣ P-T^3) :
    localJac 6 2 P T ≠ 0 ∧
      ∀ {i L}, First (localJac 6 2 P T) i L → Gaps 2 L → 38 ≤ 6*i+L.natDegree := by
  have h₀ : Sieve.children 3 5 2 3 5 (Sieve.survives 3 5 5) = false := by decide +kernel
  have hn := end_ne u h₀ (a := 1) (b := 3) (by decide) rfl (d := 1) rfl (by decide)
    ht (by decide) (by decide)
  norm_num at hn
  refine ⟨hn,?_⟩
  intro i L hi hg
  have hh := end_order u h₀ (a := 1) (b := 3) (by decide) rfl ht (by decide) (by decide) hi
  have := hg.order_bound hw
  omega

theorem child_lift (u : Chart (center w (focus 3 2 30 P)) Q 3 5 2 3 5) (hw : w ≠ 0)
    (hp : Bound (inward 3 2) P (-90)) (ht : Bound (inward 3 2) T (-30))
    (hd : x K^17 ∣ P-T^3) (hg : g.natDegree = 10)
    (hf : border (focus 3 2 30 P) = g^3) :
    x K^2 ∣ focus 3 2 30 P-(focus 3 2 10 T)^3 := by
  apply focus_power (a := 3) (b := 2) (r := 3) (m := 10) hp ht (by decide)
    (by decide) hd (by decide) (by decide) (by decide) hg hf
  intro i L hr hdeg hgaps
  have hh := end_error u (a := 1) (b := 3) (by decide +kernel) (by decide) rfl hr
  have := hgaps.order_bound hw
  omega

theorem stage (u : Chart P Q 3 5 16 3 10) (t : Tie P Q 3 5 10 3 2)
    (v : Cut 3 5 16 3 10 3 2 2 3) (s : Split P Q H 3 5 10 3 2)
    (hw : w ≠ 0) (hm : (col H).rootMultiplicity w = 5)
    (hd : x K^17 ∣ P-T^3) :
    localJac 48 16 P T ≠ 0 ∧
      ∀ {n h}, First (localJac 48 16 P T) n h → 740 ≤ 12*n+19*h.natTrailingDegree := by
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
    focus_bracket t.first ht t.coprime t.bp u.kp hn (A := 6) (B := 2) (by decide) (by decide)
  have := hr hi hgap
  omega

structure Heavy (P : Plane K) (z : K) : Prop where
  lift : ∀ {i : ℕ} {L : K[X]}, PowerRow 3 P i L → i ≤ 16 → 20 ≤ L.rootMultiplicity z
  detect : ∀ {T : Plane K}, x K^17 ∣ P-T^3 → localJac 48 16 P T ≠ 0 ∧
    ∀ {n h}, First (localJac 48 16 P T) n h → 740 ≤ 12*n+19*h.rootMultiplicity z

open Opposite

theorem heavy (h : Chart (center z P) (center z Q) 3 5 16 3 10)
    (hi : Index 3 5 16 125 P Q f n) (hz : f.rootMultiplicity z = 10) :
    n = 104 ∧ Heavy P z := by
  obtain ⟨U,V,a,b,d,e,path,u,t,v,he|⟨ht,H,s,hm⟩⟩ := h.resolve
  · exact absurd (u.gridEnd t v he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split u (transfer h.parent_index path.border_eq.1)
    (grid_one _) (grid_one _) t v ht s hm
  rw [show live 3 5 16 3 10 0 1 10 = [⟨3,2,2,3,0,[5]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,_,h₁⟩ := hl
  obtain ⟨w,hw,h₂⟩ := realize (s.col_ne t.bp) ho (show 5 ∈ masses L by simp [h₁])
  have he := hi.exact_of_split hz path u t v s (w := w) (by rw [h₂]; decide) (by rw [h₂]; decide)
    (by rw [h₂]; decide)
  refine ⟨by omega,?_⟩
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

end J2.TenSplit
