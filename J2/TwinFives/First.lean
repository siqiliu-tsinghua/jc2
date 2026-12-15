module

public import J2.TwinFives.Ends
public import J2.Residue.FirstIndex

/-! # Read a first index on the fivefold center through arbitrary common shifts -/

@[expose] public section
noncomputable section
namespace J2.TwinFives
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {A B T W : Plane K} {a b d e N M : ℕ}

/-- The same first index works for any weight nonzero at the center. -/
structure First (P Q : Plane K) (i : ℕ) : Prop where
  prior : ∀ {j : ℕ} {G : Plane K} {v : K}, j < i → Value P (G*Q) 10 384 j v → v = 0
  nonzero : ∀ {G : Plane K}, (border G).eval 0 ≠ 0 → Value P (G*Q) 10 384 i 0 → False

omit [CharZero K] [IsAlgClosed K] in
theorem lift {α β : K} (path : Shifts 2 3 5 5 P Q U V) (t : Tie U V 2 3 5 a b)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (h : Face 2 3 d e 5 (MvPolynomial.C α*focus a b 10 U)
      (MvPolynomial.C β*focus a b 15 V) f J)
    (hs : Signal (MvPolynomial.C α*focus a b 10 U) (MvPolynomial.C β*focus a b 15 V) (j+1))
    (hi : j+1+a*15 = b*i+a*9) (hj : j+1 < 128)
    (hn : a*10+(a*15+128) ≤ b*384) : First P Q i := by
  constructor
  · intro l G v hl hv
    obtain ⟨W,_,hw⟩ := path.weighted hv (by decide)
    by_contra hz
    have hq : x K^(a*15) ∣ zoom a b (W*V) := by
      have hh := t.second
      rw [← Nat.cast_mul] at hh
      rw [map_mul,zoom_eq hh]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hu := hw.zoom_min hz (by decide) t.ap t.bp t.first hq (by omega)
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le' hu
    have hv' := hw.focus_weight (by decide) t.ap t.bp t.first t.second ha β hp.symm hn
    have h₀ := Nat.mul_lt_mul_of_pos_left hl t.bp
    exact mul_ne_zero (div_ne_zero hb ha) hz (hs.prior (by omega : p < j+1) hv')
  intro G hg hv
  obtain ⟨W,hW,hw⟩ := path.weighted hv (by decide)
  have hv' := hw.focus_weight (by decide) t.ap t.bp t.first t.second ha β hi hn
  rw [mul_zero] at hv'
  exact hs.nonzero (hv'.discard (by decide) hj (by rw [h.first]; exact h.monic.pow _)
    (by rw [h.first,natDegree_pow,h.degree]) hg (by rw [zoom_border t.ap t.bp,hW])
    (fun h' => hs.prior (by omega) h'))

theorem options {xs : List ℕ}
    (hm : (⟨a,b,d,e,q,xs⟩ : Choice) ∈ live 2 3 10 5 10 0 1 5) :
    (a = 1 ∧ b = 1 ∧ d = 5 ∧ e = 4 ∧ (∀ i ∈ q::xs, i ≤ 3) ∧ (∃ i ∈ q::xs, 2 ≤ i)) ∨
    (a = 1 ∧ b = 2 ∧ d = 15 ∧ e = 9 ∧ q = 1 ∧ xs = [2]) ∨
    (a = 7 ∧ b = 4 ∧ d = 5 ∧ e = 13 ∧ q = 1 ∧ xs = [1]) := by
  have hh : (live 2 3 10 5 10 0 1 5).all (fun p =>
    (decide (p.a = 1 ∧ p.b = 1 ∧ p.d = 5 ∧ p.e = 4) && (p.zero::p.orders).all (· ≤ 3)
      && (p.zero::p.orders).any (2 ≤ ·)) ||
    decide (p.a = 1 ∧ p.b = 2 ∧ p.d = 15 ∧ p.e = 9 ∧ p.zero = 1 ∧ p.orders = [2]) ||
    decide (p.a = 7 ∧ p.b = 4 ∧ p.d = 5 ∧ p.e = 13 ∧ p.zero = 1 ∧ p.orders = [1])) = true :=
    by decide +kernel
  simpa only [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq,
    and_assoc,or_assoc] using List.all_eq_true.mp hh _ hm

theorem first (h : Chart P Q 2 3 10 5 5) :
    ∃ i, 12 ≤ i ∧ i ≤ 14 ∧ First P Q i := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 10) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  obtain ⟨α,β,J,hα,hβ,hf⟩ := normalized_child g t c s
  let f := GD.unitLeading (col H)
  have hn := s.col_ne t.bp
  rcases options hL with ⟨rfl,rfl,rfl,rfl,hc,hx⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩|
    ⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · have hu (z : K) : f.rootMultiplicity z ≤ 3 := by
      by_cases hz : z = 0
      · rw [hz,ho.order_zero]; exact hc _ List.mem_cons_self
      rw [ho.order hz]
      by_contra! he
      have := hc _ (List.mem_cons_of_mem _ ((Opposite.masses_mem L).mpr
        ⟨_,(GD.root_mem ho.ne).mpr (by omega : 0 < L.rootMultiplicity (z^1)),rfl⟩))
      omega
    have hw : ∃ z : K, 2 ≤ f.rootMultiplicity z := by
      obtain ⟨i,hi,hq⟩ := hx
      rcases List.mem_cons.mp hi with rfl|hi
      · exact ⟨0,by rw [ho.order_zero]; exact hq⟩
      obtain ⟨z,_,hz⟩ := Cluster.realize hn ho hi
      exact ⟨z,by rw [GD.unit_order hn,hz]; exact hq⟩
    rcases integer hf hu hw with hh|hh
    · exact ⟨12,le_rfl,by decide,lift path t hα hβ hf hh rfl (by decide) (by decide)⟩
    exact ⟨13,by decide,by decide,lift path t hα hβ hf hh rfl (by decide) (by decide)⟩
  · rw [h₀] at ho
    have hh := half hf ho hl
      ((t.first.focus_character t.bp (by decide) (by decide)).scale α)
      ((t.second.focus_character_of_dvd t.bp (by decide) (by decide)).scale β)
    exact ⟨14,by decide,le_rfl,lift path t hα hβ hf hh rfl (by decide) (by decide)⟩
  rw [h₀] at ho
  refine ⟨12,le_rfl,by decide,lift path t hα hβ hf (j := 5) ⟨?_,?_⟩ rfl (by decide) (by decide)⟩
  · intro j G v hj hv
    apply (side hf).quarter _ hv hj
    intro z
    by_cases hz : z = 0
    · rw [hz,ho.order_zero]
    rw [ho.order hz]
    by_contra! hx
    have hh := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr
      (by omega : 0 < L.rootMultiplicity (z^4)),rfl⟩
    rw [hl,List.mem_singleton] at hh
    omega
  exact quarter hf ho hl
    ((t.first.focus_character_of_dvd t.bp (by decide) (by decide)).scale α)
    ((t.second.focus_character_of_dvd t.bp (by decide) (by decide)).scale β)

end J2.TwinFives
