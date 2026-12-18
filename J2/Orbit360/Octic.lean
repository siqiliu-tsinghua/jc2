module

public import J2.Orbit360.Adjustment
public import J2.Approx.Window

/-! # Direct and reciprocal traces on the octic column -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


structure Octic (P Q : Plane K) (f : K[X]) (J γ δ : K) : Prop extends
    Face 3 4 2 5 8 P Q f J where
  width : (coeffX P 1).natDegree ≤ 24
  direct : ∀ l ≤ 2, AtIndex P (test γ δ ^ l * Q) 24 160 3 0
  square : AtIndex (P^2) (test γ δ ^ 2 * Q^2) 48 160 5 0
  reciprocal : AtIndex Q (test γ δ ^ 2 * P^2) 32 160 5 0

def Pure (f : K[X]) := ∀ y, f.rootMultiplicity y ≤ 1
def Mixed (f : K[X]) := f.rootMultiplicity 0 = 4 ∧ ∀ y, y ≠ 0 → f.rootMultiplicity y ≤ 1

theorem width_bound (h : Bound (dir (-1) 2) P 48) (a δ : K) :
    (coeffX (center δ (MvPolynomial.C a*P)) 1).natDegree ≤ 24 := by
  rw [coeffX_center,natDegree_comp,natDegree_X_add_C,mul_one]
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [coeffX_coeff,entry,MvPolynomial.coeff_C_mul]
  apply mul_eq_zero_of_right
  by_contra hc
  have := h _ (MvPolynomial.mem_support_iff.mpr hc)
  rw [wt_dir,idx_left,idx_right] at this
  omega

theorem locate (hf : f ≠ 0) (hd : f.natDegree = 8)
    (hx : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 4)
    (hw : ∃ z, f.rootMultiplicity z = 1) :
    ∃ δ, Pure (f.comp (X+C δ)) ∨ Mixed (f.comp (X+C δ)) := by
  by_cases hz : ∃ z, f.rootMultiplicity z = 4
  · obtain ⟨z,hz⟩ := hz
    obtain ⟨w,hw⟩ := hw
    refine ⟨z,.inr ⟨?_,?_⟩⟩
    · rw [order_comp hf (by simp),eval_add,eval_X,eval_C,zero_add,hz]
    intro x hx'
    rw [order_comp hf (by simp),eval_add,eval_X,eval_C]
    refine (hx _).resolve_right fun ht => ?_
    have h₁ : x+z ≠ w := by
      intro he
      rw [he,hw] at ht
      contradiction
    have h₂ : z ≠ w := by
      intro he
      rw [he,hw] at hz
      contradiction
    have := three_orders hf (show x+z ≠ z by simpa using hx') h₁ h₂
    omega
  exact ⟨0,.inl (by simpa using show Pure f from fun x => (hx x).resolve_right (fun h => hz ⟨x,h⟩))⟩

variable [CharZero K] [IsAlgClosed K]
open DoubleSix

theorem Mother.octic_child (h : Mother 8 P Q f J z)
    (hp : Level (dir 1 1) P 54) (hq : Level (dir 1 1) Q 72)
    (α : K) (h₁ : U = subst (x K) (shiftY 1 α) (center z P))
    (h₂ : V = subst (x K) (shiftY 1 α) (center z Q))
    (hu : border U ≠ 0)
    (tp : Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) U (-((↑(2:ℕ):ℤ)*↑(3*8:ℕ))))
    (tq : Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) V (-((↑(2:ℕ):ℤ)*↑(4*8:ℕ))))
    (g : Face 3 4 2 5 8 (MvPolynomial.C a*focus 2 1 (3*8) U)
      (MvPolynomial.C b*focus 2 1 (4*8) V) A v)
    (ha : a ≠ 0) (hb : b ≠ 0) (δ : K) :
    Octic (center δ (MvPolynomial.C a*focus 2 1 (3*8) U))
      (center δ (MvPolynomial.C b*focus 2 1 (4*8) V)) (A.comp (X+C δ)) v (2*z)⁻¹ δ := by
  subst U V
  refine ⟨g.translate δ,width_bound (by simpa using (Cluster.top tp (by decide) hu).bound) _ _,?_,?_,?_⟩
  · intro l hl
    have hv := h.vanish hp hq (probe_test z α δ l) (p := 1) (q := 1) (i := 21+l*2)
      (by decide) (by decide) (by omega) (by omega)
      (by rw [Nat.ModEq]; omega) (by omega) (by intro hh; contradiction)
    rw [pow_one] at hv
    have hw := hv.shift (by decide) (by decide : 0 < 1) α
    rw [map_mul,map_pow,map_mul,map_pow] at hw
    have hu := reweight (focus_value (j := 3) (M := 160) hw (by decide)
      (by decide) (by decide) tp tq (zoom_probe h.nz α δ l) (by omega) (by omega))
      (by decide) ha b δ
    rwa [raw_center,pow_one] at hu
  · have hv := h.vanish hp hq (probe_test z α δ 2) (p := 2) (q := 2) (i := 43)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by intro hh; contradiction)
    have hw := hv.shift (by decide) (by decide : 0 < 1) α
    rw [map_mul,map_pow,map_pow,map_mul,map_pow,map_pow] at hw
    have he := reweight (focus_value (j := 5) (M := 160) hw (by decide)
      (by decide) (by decide) (tp.inward_power 2) tq (zoom_probe h.nz α δ 2)
      (by decide) (by decide)) (by decide) (pow_ne_zero 2 ha) b δ
    rw [raw_center,show 2*3*8 = 2*(3*8) by rfl,tp.focus_power,map_pow MvPolynomial.C,← mul_pow, map_pow (center δ)] at he
    exact he
  have hw := (h.backward hp hq (probe_test z α δ 2)).shift (by decide) (by decide : 0 < 1) α
  rw [map_mul,map_pow,map_mul,map_pow] at hw
  have hu := reweight (focus_value (j := 5) (M := 160) hw (by decide)
    (by decide) (by decide) tq tp (zoom_probe h.nz α δ 2) (by decide) (by decide))
    (by decide) hb a δ
  rwa [raw_center] at hu


open Opposite in
theorem Mother.octic (h : Mother 8 P Q f J z)
    (hp : Level (dir 1 1) P 54) (hq : Level (dir 1 1) Q 72) :
    ∃ U V : Plane K, ∃ g J γ δ, (∀ c, Octic U (fixQ 2 c U V) g J γ δ) ∧ (Pure g ∨ Mixed g) := by
  have h₁ := h.chart (h.heavy z rfl) (by decide)
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h₁.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer (h.index z) path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  have ht : (live 3 4 18 7 2 0 1 8).all (fun p =>
      decide (p.a = 2 ∧ p.b = 1 ∧ p.d = 2 ∧ p.e = 5 ∧
        (p.zero ≤ 1 ∨ p.zero = 4) ∧ 1 ∈ p.orders) &&
      p.orders.all (fun i => decide (i ≤ 1 ∨ i = 4))) = true := by decide +kernel
  have hh := List.all_eq_true.mp ht _ hL
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨rfl,rfl,rfl,rfl,hz,hx⟩,hl⟩ := hh
  obtain ⟨a,b,J,ha,hb,hf⟩ := normalized_child g t c s
  obtain ⟨x₀,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho hx
  have hm (y : K) : (GD.unitLeading (col H)).rootMultiplicity y ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity y = 4 := by
    by_cases hy : y = 0
    · rwa [hy,ho.order_zero]
    rw [ho.order hy,pow_one]
    by_cases hv : L.rootMultiplicity y = 0
    · simp [hv]
    exact of_decide_eq_true (List.all_eq_true.mp hl _ ((masses_mem L).mpr
      ⟨y,(GD.root_mem ho.ne).mpr (by omega),rfl⟩))
  obtain ⟨δ,hδ⟩ := locate hf.monic.ne_zero hf.degree hm
    ⟨x₀,(GD.unit_order (s.col_ne t.bp) x₀).trans hx⟩
  obtain ⟨α,hu,hv⟩ := Sixfold.linear path t (by decide)
  let W := MvPolynomial.C a * focus 2 1 24 U
  let Z := MvPolynomial.C b * focus 2 1 32 V
  refine ⟨center δ W,center δ Z,_,J,(2*z)⁻¹,δ,fun c => ?_,hδ⟩
  let κ := c*a/b
  obtain ⟨h',hq'⟩ := h.fix hp hq κ
  have h₂ : fixQ 18 κ U V = subst (x K) (shiftY 1 α) (center z (fixQ 18 κ P Q)) := by
    simp only [hu,hv,fixQ,center,map_sub,map_mul,map_pow,subst_C,subst_x]
  have he : Face 3 4 2 5 8 W (MvPolynomial.C b * focus 2 1 32 (fixQ 18 κ U V))
      (GD.unitLeading (col H)) J := by
    rw [fix_scaled t a b hb c]
    exact fix_face hf c
  have hr := h'.octic_child hp hq' α hu h₂ g.first.ne t.first (fix_bound t κ) he ha hb δ
  change Octic (center δ W) (center δ (MvPolynomial.C b * focus 2 1 32 (fixQ 18 κ U V)))
    _ _ _ _ at hr
  rw [fix_scaled t a b hb c] at hr
  simpa only [W,Z,fixQ,center,map_sub,map_mul,map_pow,subst_C,subst_x] using hr

end J2.Orbit360
