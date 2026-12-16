module

public import J2.TwinNine.Source
public import J2.Cluster.Unique

/-! # Excluding the slope thirteen fourths with the index from the other branch -/

@[expose] public section
noncomputable section
namespace J2.TwinNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R T U V W A B : Plane K} {f g l L : K[X]} {u v w z a b c δ J : K}
    {F : ℕ → Plane K → Plane K → Plane K}

theorem choices : live 2 3 30 5 30 0 1 9 =
    [⟨3,1,3,2,8,[1]⟩,⟨3,1,3,2,1,[8]⟩,⟨3,1,3,2,0,[8,1]⟩,⟨13,4,3,7,5,[1]⟩] := by
  decide +kernel

variable [IsAlgClosed K]

/-- Both integral approaches to the 8+1 split have a second, ramified
alternative. The first common coefficient rules it out. -/
structure Approach (D E q i j : ℕ) : Prop where
  data : D = 3+9*q ∧ E = 2+q ∧ i = 13*(1+3*q) ∧ j = 3+10*q
  precision : q*18+(q*27+30) ≤ 180
  direct : Sieve.gridEnd 2 3 D E 0 1 9 = false
  options : live 2 3 D E D 0 1 9 =
    [⟨q,1,3,2,8,[1]⟩,⟨q,1,3,2,1,[8]⟩,⟨q,1,3,2,0,[8,1]⟩,⟨4*q+1,4,3,7,5,[1]⟩]

theorem approach : Approach 30 5 3 130 33 :=
  ⟨by decide,by decide,by decide +kernel,choices⟩

variable {D E N q i j : ℕ}

theorem resolve (step : Approach D E q i j) (h : Face 2 3 D E N P Q f J) (hz : f.rootMultiplicity z = 9)
    (hi : Index 2 3 D ((2+3)*D-E) P Q f i) :
    ∃ U V H : Plane K, ∃ a b : K,
      Shifts 2 3 E 9 (center z P) (center z Q) U V ∧
      Chart U V 2 3 D E 9 ∧ Tie U V 2 3 9 q 1 ∧ Cut 2 3 D E 9 q 1 3 2 ∧
      Split U V H 2 3 9 q 1 ∧ (col H).rootMultiplicity a = 8 ∧
      (col H).rootMultiplicity b = 1 ∧ a ≠ b := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,hend|⟨hlt,H,s,hm⟩⟩ := (h.chart hz (by have := step.data; omega)).resolve
  · exact absurd (g.gridEnd t c hend (grid_one _) (grid_one _)) (by simp [step.direct])
  have hp : Parent U 2 D D := fun _ _ h _ => h
  obtain ⟨L,ho,hl⟩ := Cluster.split g hp (grid_one _) (grid_one _) t c hlt s hm
  rw [step.options] at hl
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
  have hn := s.col_ne t.bp
  rcases hl with h₁|h₁|h₁|h₁
  · obtain ⟨rfl,rfl,rfl,rfl,h₀,hL⟩ := h₁
    obtain ⟨x,hx,hh⟩ := Cluster.realize hn ho (show 1 ∈ Opposite.masses L by simp [hL])
    exact ⟨U,V,H,0,x,path,g,t,c,s,h₀,hh,Ne.symm hx⟩
  · obtain ⟨rfl,rfl,rfl,rfl,h₀,hL⟩ := h₁
    obtain ⟨x,hx,hh⟩ := Cluster.realize hn ho (show 8 ∈ Opposite.masses L by simp [hL])
    exact ⟨U,V,H,x,0,path,g,t,c,s,hh,h₀,hx⟩
  · obtain ⟨rfl,rfl,rfl,rfl,_,hL⟩ := h₁
    obtain ⟨x,_,hx⟩ := Cluster.realize hn ho (show 8 ∈ Opposite.masses L by simp [hL])
    obtain ⟨y,_,hy⟩ := Cluster.realize hn ho (show 1 ∈ Opposite.masses L by simp [hL])
    exact ⟨U,V,H,x,y,path,g,t,c,s,hx,hy,by rintro rfl; omega⟩
  obtain ⟨rfl,rfl,rfl,rfl,h₀,_⟩ := h₁
  have he := hi.exact_of_split hz path g t c s (w := 0)
    (by rw [h₀]; decide) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have := step.data
  omega

def pair (a b : K) := (X-C a)^8*(X-C b)
def stem (u a b : K) := C u*pair a b

omit [IsAlgClosed K] [CharZero K] in
theorem monic_pair (a b : K) : (pair a b).Monic :=
  ((monic_X_sub_C a).pow 8).mul (monic_X_sub_C b)

omit [IsAlgClosed K] [CharZero K] in
theorem degree_pair (a b : K) : (pair a b).natDegree = 9 := by
  rw [pair,((monic_X_sub_C a).pow 8).natDegree_mul (monic_X_sub_C b),natDegree_pow,
    natDegree_X_sub_C,natDegree_X_sub_C]

omit [IsAlgClosed K] [CharZero K] in
theorem front_power {r : ℕ} (hp : Bound (inward q 1) U (-((q:ℤ)*↑(r*9:ℕ))))
    (hs : (border U).coeff (r*9) = u^r)
    (he : ∃ c : K, c ≠ 0 ∧ border (focus q 1 (r*9) U) = C c*(pair a b)^r) :
    border (focus q 1 (r*9) U) = (stem u a b)^r := by
  obtain ⟨c,_,hc⟩ := he
  have hd : (pair a b^r).natDegree = r*9 := by rw [natDegree_pow,degree_pair]
  have ht := hp.initial_top (by decide)
  change (border (focus q 1 (r*9) U)).coeff (r*9) = _ at ht
  rw [hc,hs,coeff_C_mul,← hd,((monic_pair a b).pow r).coeff_natDegree,mul_one] at ht
  rw [hc,ht,stem,mul_pow,map_pow]

structure Stage (P Q : Plane K) (J u a b : K) : Prop where
  hn : J ≠ 0
  hu : u ≠ 0
  ne : a ≠ b
  first : border P = stem u a b^2
  second : border Q = stem u a b^3
  equation : localJac 6 9 P Q = MvPolynomial.C J*x K^13
  chart : Chart (center a P) (center a Q) 2 3 3 2 8

omit [IsAlgClosed K] in
theorem stage (h : Face 2 3 D E N P Q f J) (hz : f.rootMultiplicity z = 9)
    (path : Shifts 2 3 E 9 (center z P) (center z Q) U V)
    (hg : Chart U V 2 3 D E 9) (t : Tie U V 2 3 9 q 1)
    (hc : Cut 2 3 D E 9 q 1 3 2) (s : Split U V H 2 3 9 q 1)
    (ha : (col H).rootMultiplicity a = 8) (hb : (col H).rootMultiplicity b = 1)
    (hne : a ≠ b) :
    Stage (focus q 1 18 U) (focus q 1 27 V) J (amplitude f 9 z) a b := by
  obtain ⟨M,hM,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hM
  have hJ := inward_source t.first t.second (path.keep (h.centered z))
  have he := hc.weight
  have hh := hc.source
  have h₁ : (↑(2*D:ℕ):ℤ)-q*18 = 6 := by omega
  have h₂ : (↑(3*D:ℕ):ℤ)-q*27 = 9 := by omega
  have h₃ : (-((q:ℤ)*18) - q*27 + q + ↑((2+3)*D-E:ℕ)).toNat = 13 := by omega
  norm_num only [Nat.cast_one,Int.cast_one,one_mul,← sub_eq_add_neg,Nat.cast_mul,
    Nat.cast_ofNat] at hJ h₁ h₂
  rw [h₁,h₂] at hJ
  norm_num at h₃
  rw [h₃] at hJ
  obtain ⟨hm,hd,hp,hq⟩ := s.normalized t
  have hs := s.col_ne t.bp
  have hf : GD.unitLeading (col H) = pair a b := by
    simpa only [pair,pow_one] using pair_roots hm hd
      ((GD.unit_order hs _).trans ha) ((GD.unit_order hs _).trans hb) hne
  rw [hf] at hp hq
  rw [amplitude_factor hM]
  exact ⟨h.jn,hn,hne,front_power (r := 2) t.first
    (by rw [path.border_eq.1]; exact centered_top h.first hM) hp,
    front_power (r := 3) t.second (by rw [path.border_eq.2]; exact centered_top h.second hM) hq,
    hJ,hg.child t hc s _ ha (by decide)⟩

/-- The other root is silent at the third residue, so the full value
is the eightfold value, with the original Jacobian normalization. -/
theorem Stage.angle (h : Stage P Q J u a b) (hv : AtIndex P Q 18 30 3 v) :
    Eightfold.Angle.Law (3*J) (u*(a-b)) v := by
  have ht : Source P Q 6 9 2 := ⟨J,by norm_num; exact h.equation⟩
  have hp : border P = C (u^2)*((X-C a)^16*(X-C b)^2) := by
    rw [h.first,stem,pair,mul_pow,map_pow,mul_pow,← pow_mul]
  have ho := AtIndex.only (k := 16) (l := 2) hv (by decide) (by decide) (by decide)
    (pow_ne_zero 2 h.hu) h.ne hp ht.single (by decide) (by decide)
  have hj : localJac 6 9 (center a P) (center a Q) = MvPolynomial.C J*x K^13 := by
    rw [center,localJac_subst_y,h.equation]
    simp [y]
  have he : stem u a b = (X-C a)^8*(C u*(X-C b)) := by unfold stem pair; ring
  obtain ⟨L,M,T,form,hT,hT',hdiv⟩ := h.chart.contribution h.first h.second hj
    (a := 1) (b := 3) (d := 1) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) he ho
  norm_num at form
  exact Eightfold.Angle.law form (mul_ne_zero h.hu (sub_ne_zero.mpr h.ne))
    (mul_ne_zero (by norm_num) h.hn) hT hT' hdiv

end J2.TwinNine
