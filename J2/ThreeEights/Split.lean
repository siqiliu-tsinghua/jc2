module

public import J2.ThreeEights.Source
public import J2.Cluster.Unique
public import J2.CommonRow.Compatible
public import J2.CommonRow.Coefficient
public import J2.ThreeEights.Reduction

/-! # The first split at each of the three centres -/

@[expose] public section
noncomputable section
namespace J2.ThreeEights
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R T U V W A B : Plane K} {f g l L : K[X]} {u v w z a b c δ J : K}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [IsAlgClosed K]

theorem resolve (h : Face 2 3 12 4 24 P Q f J) (hz : f.rootMultiplicity z = 8)
    (hi : Index 2 3 12 56 P Q f 51) :
    ∃ U V H : Plane K, ∃ a b : K,
      Shifts 2 3 4 8 (center z P) (center z Q) U V ∧
      Chart U V 2 3 12 4 8 ∧ Tie U V 2 3 8 1 1 ∧ Cut 2 3 12 4 8 1 1 4 3 ∧
      Split U V H 2 3 8 1 1 ∧ (col H).rootMultiplicity a = 7 ∧
      (col H).rootMultiplicity b = 1 ∧ a ≠ b := by
  have hp := parent_of_order (D := 12) (by decide : 0 < 2) h.monic.ne_zero h.first
    (show f.rootMultiplicity z ∣ 8 by rw [hz]) z
  obtain ⟨U,V,H,i,j,d,e,L,path,g,t,c,s,ho,hl⟩ :=
    hi.choices hz (h.chart hz (by decide)) hp (by decide +kernel)
  have he : ∀ x ∈ (live 2 3 12 4 4 0 1 8).filter (compatible 2 3 12 51),
      x.a = 1 ∧ x.b = 1 ∧ x.d = 4 ∧ x.e = 3 ∧ (x.zero = 7 ∨ 7 ∈ x.orders) ∧
        (x.zero = 1 ∨ 1 ∈ x.orders) := by decide +kernel
  obtain ⟨rfl,rfl,rfl,rfl,hu,hv⟩ := he _ hl
  have root (n : ℕ) (hr : (col H).rootMultiplicity 0 = n ∨ n ∈ Opposite.masses L) :
      ∃ a, (col H).rootMultiplicity a = n := by
    rcases hr with ha|ha
    · exact ⟨0,ha⟩
    obtain ⟨a,_,ha⟩ := Cluster.realize (s.col_ne t.bp) ho ha
    exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := root 7 hu
  obtain ⟨b,hb⟩ := root 1 hv
  exact ⟨U,V,H,a,b,path,g,t,c,s,ha,hb,by rintro rfl; omega⟩

def pair (a b : K) := (X-C a)^7*(X-C b)
def stem (u a b : K) := C u*pair a b

omit [IsAlgClosed K] [CharZero K] in
theorem monic_pair (a b : K) : (pair a b).Monic :=
  ((monic_X_sub_C a).pow 7).mul (monic_X_sub_C b)

omit [IsAlgClosed K] [CharZero K] in
theorem degree_pair (a b : K) : (pair a b).natDegree = 8 := by
  rw [pair,((monic_X_sub_C a).pow 7).natDegree_mul (monic_X_sub_C b),natDegree_pow,
    natDegree_X_sub_C,natDegree_X_sub_C]

omit [IsAlgClosed K] [CharZero K] in
theorem front_power {r : ℕ} (hp : Bound (inward 1 1) U (-((1:ℤ)*↑(r*8:ℕ))))
    (hs : (border U).coeff (r*8) = u^r)
    (he : ∃ c : K, c ≠ 0 ∧ border (focus 1 1 (r*8) U) = C c*(pair a b)^r) :
    border (focus 1 1 (r*8) U) = (stem u a b)^r := by
  obtain ⟨c,_,hc⟩ := he
  have hd : (pair a b^r).natDegree = r*8 := by rw [natDegree_pow,degree_pair]
  have ht := hp.initial_top (by decide)
  change (border (focus 1 1 (r*8) U)).coeff (r*8) = _ at ht
  rw [hc,hs,coeff_C_mul,← hd,((monic_pair a b).pow r).coeff_natDegree,mul_one] at ht
  rw [hc,ht,stem,mul_pow,map_pow]

structure Stage (P Q : Plane K) (J u a b : K) : Prop where
  hn : J ≠ 0
  hu : u ≠ 0
  ne : a ≠ b
  first : border P = stem u a b^2
  second : border Q = stem u a b^3
  equation : localJac 8 12 P Q = MvPolynomial.C J*x K^17
  chart : Chart (center a P) (center a Q) 2 3 4 3 7

omit [IsAlgClosed K] in
theorem stage (h : Face 2 3 12 4 24 P Q f J) (hz : f.rootMultiplicity z = 8)
    (path : Shifts 2 3 4 8 (center z P) (center z Q) U V)
    (hg : Chart U V 2 3 12 4 8) (t : Tie U V 2 3 8 1 1)
    (hc : Cut 2 3 12 4 8 1 1 4 3) (s : Split U V H 2 3 8 1 1)
    (ha : (col H).rootMultiplicity a = 7) (hb : (col H).rootMultiplicity b = 1)
    (hne : a ≠ b) :
    Stage (focus 1 1 16 U) (focus 1 1 24 V) J (amplitude f 8 z) a b := by
  obtain ⟨M,hM,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hM
  have hJ := inward_source t.first t.second (path.keep (h.centered z))
  norm_num at hJ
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

theorem Stage.angle (h : Stage P Q J u a b) (hv : AtIndex P Q 16 30 4 v) :
    ∃ σ, OneSixtyEight.Seven.Frame σ ∧ Check.value σ 257 = Check.value σ 263 ∧
      v^17*(u*(a-b))^3*(Check.value σ 101*Check.value σ 197)^4 =
        J^4*Check.value σ 257^17 := by
  have ht : Source P Q 8 12 3 := ⟨J,by norm_num; exact h.equation⟩
  have hp : border P = C (u^2)*((X-C a)^14*(X-C b)^2) := by
    rw [h.first,stem,pair,mul_pow,map_pow,mul_pow,← pow_mul]
  have ho := AtIndex.only (k := 14) (l := 2) hv (by decide) (by decide) (by decide)
    (pow_ne_zero 2 h.hu) h.ne hp ht.single (by decide) (by decide)
  have hj : localJac 8 12 (center a P) (center a Q) = MvPolynomial.C J*x K^17 := by
    rw [center,localJac_subst_y,h.equation]
    simp [y]
  have he : stem u a b = (X-C a)^7*(C u*(X-C b)) := by unfold stem pair; ring
  obtain ⟨L,M,T,form,hT,hT',hdiv⟩ := h.chart.contribution h.first h.second hj
    (a := 1) (b := 2) (d := 1) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) he ho
  norm_num at form
  obtain ⟨p,q,hq⟩ := form.compress (mul_ne_zero (by norm_num : (2:K) ≠ 0) h.hn)
    (by decide) (by decide) (by decide) (q := 17) rfl
  exact PureSevens.normalize hq h.hn hT hT' hdiv


end J2.ThreeEights
