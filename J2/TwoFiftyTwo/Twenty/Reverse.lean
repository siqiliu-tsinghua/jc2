module

public import J2.TwoFiftyTwo.Twenty.Diagonal
public import J2.Local.Blocks

/-! # The thirteenth moment on the opposite side -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R T U V W : Plane K} {z J : K}

structure Test (P Q T : Plane K) : Prop where
  tab : Table P (y K*Q) T 48 73 1
  moment : entry (invert 1 73 T) 13 47 ≠ 0
  src : Source (invert 1 48 P) (invert 1 72 Q) 24 36 (-1)
  numerator : invert 1 73 (y K*Q) = y K*invert 1 72 Q

variable [CharZero K] [IsAlgClosed K]

theorem test (g : Input P Q R z J) (hz : z ≠ 0) (hp : Level (dir 1 1) P 48)
    (hq : Level (dir 1 1) Q 72) : ∃ T, Test P Q T := by
  obtain ⟨S,hs⟩ := table (n := 72) (γ := 1) (monic_left g) (by decide) (by decide) hp hq
  have hy := bound_y K (dir 1 1)
  obtain ⟨T,ht⟩ := table (n := 73) (γ := 1) (monic_left g) (by decide) (by decide) hp
    ((hy.mul hq).mono (by decide))
  refine ⟨T,ht,(ht.reverse_entry (i := 13) rfl).trans_ne (moment g hz (ht.forward _)),
    hs.source g.source (by decide) rfl rfl,?_⟩
  have he : reindex (dir 1 1) (dir 1 1 1) 1 (y K) = y K := by
    rw [reindex_hom (MvPolynomial.isWeightedHomogeneous_X K (dir 1 1) 1)]
    simp
  unfold invert
  exact (hy.reindex_mul hq 1).trans (by rw [he]; rfl)

omit [CharZero K] [IsAlgClosed K] in
theorem Test.power (h : Test P Q T) :
    PowerSource (invert 1 48 P) (invert 1 73 (y K*Q)) 24 36 (-1) := by
  rw [h.numerator]
  exact ⟨_,_,1,by rw [pow_one]; exact dvd_mul_left _ _,rfl,h.src⟩

omit [IsAlgClosed K] in
/-- A size-24 pole at zero cannot attain equality. The extra factor Y
contributes another power of the local parameter at its next step. -/
theorem zero_pole (hj : Source P Q 24 36 (-1))
    (h : Piece P (y K*Q) U W 24 100) (hu : border U = X^24)
    (hw : entry W 13 23 ≠ 0)
    (hq : Bound (inward 1 1) P (-24)) : False := by
  have hh := h.zoom (a := 1) (b := 1) (by decide) hu (by decide) (by decide) hq
    (l := 37) (by decide)
  have ha := hj.change (a := 1) (b := 1) (k := 24) (by decide) (by decide) hq
  have he := (h.starts (by decide) hu (by decide)).column_degree
      (a := 1) (b := 1) (by decide) (by decide) hq
  have ht : x K^36 ∣ zoom 1 1 Q := by
    simpa using (ha.power 1).regular (by decide) (by rw [he]; decide)
  apply (entry_zoom 1 (by decide : 0 < 1) W 13 23).trans_ne hw
  apply hh.cancel (by decide)
  rw [map_mul,show zoom 1 1 (y K) = x K*y K by simp [zoom]]
  obtain ⟨S,hs⟩ := ht
  rw [hs]
  exact ⟨y K*S,by ring⟩

theorem Test.witness (h : Test P Q T) :
    ∃ (a : K) (k : ℕ), 24 ≤ k ∧ k ≤ 48 ∧
      (faceCol (dir 1 1) 48 P).rootMultiplicity a = k ∧
      (k = 24 → a ≠ 0 ∧ Bound (axis 0) (subst (x K) (shiftY 1 a) P) 24) := by
  obtain ⟨a,k,U,W,hk,hk',he,hw,hu,hr⟩ := (h.tab.reverse 100).pole
    (by decide) (by decide) h.moment
  have ht := hw.power_weight hk hu (by decide) hr (h.power.centered a) (by omega)
  have hf : border (invert 1 48 P) = faceCol (dir 1 1) 48 P := h.tab.first.border_reindex 1
  rw [hf] at he
  refine ⟨a,k,by omega,hk',he,?_⟩
  rintro rfl
  have hb := hw.power_sharp hk hu (by decide) hr (h.power.centered a)
    (by decide) (by decide) (by decide)
  refine ⟨?_,Bound.after_shear (a := 48) (b := 24) h.tab.first a hb⟩
  rintro rfl
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  rw [hc,AlgHom.id_apply,AlgHom.id_apply,h.numerator] at hw
  rw [hc,AlgHom.id_apply] at hb
  exact zero_pole h.src hw hu hr hb

theorem Test.tilted (h : Test P Q T) {a b u : ℕ} (hb : 0 < b)
    (he : u+a = b*1) (hu : 2*u < b) (hq : Level (dir b a) P 48) :
    ∃ (z : K) (k : ℕ), 24 ≤ k ∧ k ≤ 48 ∧
      (faceCol (dir b a) (↑(48:ℕ)*a) P).rootMultiplicity z = k := by
  let i := b*13+u*46
  let E := b*24-u*48
  let N := i+2*E+1
  have hle : u*48 ≤ b*24 := by omega
  have hv := h.tab.tilt hq he (u+N)
  have hr : entry (zoom u b (invert 1 73 T)) (b*13+u*47) 47 ≠ 0 := by
    rw [entry_zoom u hb]; exact h.moment
  rw [h.numerator,map_mul,show zoom u b (y K) = x K^u*y K by simp [zoom],mul_assoc] at hv
  obtain ⟨S,hs,hs'⟩ := hv.unpad
  have hn : entry S i 47 ≠ 0 := by
    rw [hs',show b*13+u*47 = i+u by unfold i; omega,entry_pad] at hr
    exact hr
  have hi : i+2*E < N := Nat.lt_succ_self _
  obtain ⟨a',k,U,W,hk,hl,hz,hw,hw',hr'⟩ := hs.pole (by decide) (by omega : i < N) hn
  obtain ⟨hg,hg'⟩ := Residue.tilt h.tab.first hq he
  have hj := h.src.change (by decide) hle hg
  rw [hg'] at hj
  have hp : PowerSource _ (y K*zoom u b (invert 1 72 Q)) E (b*36) (b*(-1:ℤ)-u) :=
    ⟨_,_,1,by rw [pow_one]; exact dvd_mul_left _ _,(Nat.mul_one _).symm,hj⟩
  have hw'' := hw.power_weight hk hw' hi hr' (hp.centered a')
    (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
      |>.trans (Int.natCast_nonneg _))
  have he' : (E:ℤ)+i-↑(b*36:ℕ) = b-2*(u:ℤ) := by unfold E i; omega
  rw [he'] at hw''
  unfold Level at hq
  rw [dir_one] at hq
  rw [hq.border_reindex] at hz
  refine ⟨a',k,?_,hl,hz⟩
  apply Int.ofNat_le.mp
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < b-2*(u:ℤ) by omega)
  exact le_trans (by unfold E; omega) hw''

theorem Test.mixed (h : Test P Q T) (g : Input P Q R z J)
    (hn : ¬ ∃ a : K, PureRow (dir 1 1) P 48 a) :
    ∃ a : K, a ≠ 0 ∧ (faceCol (dir 1 1) 48 P).rootMultiplicity a = 24 ∧
      Bound (axis 0) (subst (x K) (shiftY 1 a) P) 24 := by
  have hq : Level (dir 1 1) P 48 := h.tab.first
  obtain ⟨_,b,hb,hdiv⟩ := outer_pole (m := 48) (E := 24) (F := 36) (c := 2) (equation g)
    g.jn rfl (corner g) (by decide) (by decide) (by decide) (by decide)
    (by decide) hq hn
  let f := faceCol (dir 1 1) 48 P
  have hf : f ≠ 0 := (top_of_mem hq (corner g) (by simp [wt_idx])).faceCol_ne (by decide)
  have hd : f.natDegree = 48 := hq.faceCol_degree (corner g) (by decide) (by decide)
  have hlt (a : K) : f.rootMultiplicity a < 48 :=
    lt_of_le_of_ne ((order_le_degree f a).trans_eq hd)
      (fun he => hn ⟨a,full_multiplicity hf hd he⟩)
  obtain ⟨a,k,hl,_,he,hk⟩ := h.witness
  have hh : f.rootMultiplicity b = 24 := by
    change 0 < f.rootMultiplicity b at hb
    change (24:ℤ) ∣ (1:ℤ)*(f.rootMultiplicity b:ℤ) at hdiv
    rw [one_mul] at hdiv
    have := hlt b
    omega
  have heq : k = 24 := by
    change f.rootMultiplicity a = k at he
    by_cases hab : a = b
    · rwa [hab,hh,eq_comm] at he
    have := Cover.two_orders hf hab
    omega
  exact ⟨a,(hk heq).1,he.trans heq,(hk heq).2⟩

theorem Test.half (h : Test P Q T) (g : Input P Q R z J) (hz : z ≠ 0)
    (hm : MonoRow (dir 1 1) P 48) : Level (dir 2 1) P 48 := by
  have hq : Level (dir 1 1) P 48 := h.tab.first
  have hh := (hm.top (dir 2 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hq.next hh hn
  let v := blend (dir 1 1) (dir 2 1) u t
  have hx : v 0 = u+2*t := by simp [v,blend]; ring
  have hy : v 1 = u+t := by simp [v,blend]
  rw [show u*(↑(48:ℕ)*dir 1 1 1)+t*(↑(48:ℕ)*dir 2 1 1) =
      ↑(48:ℕ)*v 1 by rw [hy]; simp; ring] at hb hd
  change Level v P 48 at hb
  have he : dir (↑(u+2*t).toNat) (↑(u+t).toNat) = v := by
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),← hx,← hy]
    funext i; fin_cases i <;> rfl
  obtain ⟨a,k,hk,hl,ha⟩ := h.tilted (b := (u+2*t).toNat) (a := (u+t).toNat) (u := t.toNat)
    (by omega) (by omega) (by omega) (by rw [he]; exact hb)
  rw [he,Int.toNat_of_nonneg (by omega),← hy] at ha
  let f := faceCol v (↑(48:ℕ)*v 1) P
  have hf : f ≠ 0 := (top_of_mem hb (corner g) (by simp [wt_idx])).faceCol_ne (by omega)
  have hdeg : f.natDegree = 48 := hb.faceCol_degree (corner g) (by omega) (by omega)
  have hgap : Gaps 3 f := faceCol_drop_gaps (p := 2) ht (by omega) (by omega) _ _
  change f.rootMultiplicity a = k at ha
  have ha' : a = 0 := by
    by_contra h'
    have := hgap.order_bound h'
    omega
  subst a
  have hfull : k = 48 := by
    by_contra hh'
    obtain ⟨a,_,hp,h₀⟩ := hgap.order_at_zero hf (by omega)
    have := Nat.le_of_dvd hp ((guide g hz).2 (by omega) (by omega) (by omega) hb a)
    omega
  have hpure : PureRow v P 48 0 := full_multiplicity hf hdeg (ha.trans hfull)
  have hc : PureCorner v P 0 48 0 := by simpa [PureCorner,PureRow,wt_idx] using hpure
  have hm' : MonoRow v P 48 := by
    simpa [MonoCorner,MonoRow,wt_idx] using pure_corner_zero (by omega) hc
  rw [hm'.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

end J2.TwoFiftyTwo.Twenty
