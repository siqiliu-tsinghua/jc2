module

public import J2.FivePair.Moments
public import J2.FivePair.Matching
public import J2.GD.Jet.Amplitude

/-! # The direct fivefold angle and its finite residue windows -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable {L M H U V W : Plane K → K}

variable {A D T U₀ V₀ f₀ g₀ : K[X]} {u₀ : K}


abbrev side (m : ℕ) (P : Plane K) := Cluster.focus 3 4 m P

abbrev Low (m : ℕ) (P : Plane K) := Bound (inward 3 4) P (-((3:ℤ)*m))

theorem read_row (h : Low m P) (i j : ℕ) :
    (coeffX (side m P) i).coeff j =
      if 3*j ≤ i+3*m then
        if 4 ∣ i+3*m-3*j then (slice P j).coeff ((i+3*m-3*j)/4) else 0 else 0 := by
  have hz : zoom 3 4 P = x K^(3*m)*side m P := zoom_eq (m := 3*m) (by push_cast; exact h)
  rw [coeffX_coeff,← entry_pad (side m P) i j (3*m),← hz,← slice_coeff,slice_zoom,
    coeff_X_pow_mul',coeff_expand (by decide)]

theorem degree (h : Low m P) (i : ℕ) :
    (coeffX (side m P) i).natDegree ≤ m+i/3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [read_row h,ite_eq_right (by omega)]

theorem read_weight (hp : Low 20 P) (hq : Low 25 Q)
    {p : ℕ} (hv : Value (P^p) (y K^j*Q^p) (p*20) 256 i v)
    (hm : 0 < p*20) (he : k+(3*j+75*p) = 4*i+3*(p*20-1))
    (hn : 3*(p*20)+(3*j+75*p+16) ≤ 4*256) :
    AtIndex ((side 20 P)^p) (y K^j*(side 25 Q)^p) (p*20) 16 k v := by
  have hx : zoom 3 4 Q = x K^75*side 25 Q := zoom_eq (m := 75) hq
  have hy : zoom 3 4 (y K^j*Q^p) = x K^(3*j+75*p)*(y K^j*(side 25 Q)^p) := by
    rw [map_mul,map_pow,map_pow,hx,zoom,subst_y,mul_pow,mul_pow,← pow_mul,← pow_mul,pow_add]
    ring
  have hu : side (p*20) (P^p) = (side 20 P)^p := by
    unfold side Cluster.focus
    rw [Nat.cast_mul,show -(↑(3:ℕ)*(p*↑(20:ℕ)):ℤ) = (p:ℤ)*(-(↑(3:ℕ)*↑(20:ℕ))) by ring]
    exact hp.reindex_pow 1 p
  rw [← hu]
  exact hv.zoom_to hm (by decide : 0 < 3) (by decide : 0 < 4)
    (Bound.inward_power (a := 3) (b := 4) (m := 20) hp p) hy he hn

variable [CharZero K] [IsAlgClosed K]

theorem angular (h : Data 4 5 4 3 12 1 P Q R f J) (hz : f.rootMultiplicity z = 5)
    (hT : f = (X-C z)^5*T) :
    let U := side 20 (center z P)
    let V := side 25 (center z Q)
    ∃ f₀ g₀ a c d e t, TwoEighty.Five (border U) (border V) f₀ g₀ (T.eval z) (4*J) ∧
      Normalized f₀ a c d e t := by
  have ch := h.chart hz (by decide)
  obtain ⟨U,V,path,h',s⟩ := ch.forced (a := 3) (b := 4) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
  have form := s.endForm h' path h.first h.second (h.centered z) hT (d := 1) rfl (by decide) rfl
  norm_num at form
  obtain ⟨f₀,g₀,hh⟩ := form.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 11) rfl
  obtain ⟨a,c,d,e,t,he⟩ := normalize hh
  exact ⟨_,_,_,_,_,_,_,hh,he⟩

omit [IsAlgClosed K] in
theorem BranchRows.measure (h : BranchRows P Q L M H)
    (g : TwoEighty.Five (border (side 20 P)) (border (side 25 Q)) f₀ g₀ u J)
    (ha : Normalized f₀ a c d e t) :
    M (y K^2) = u*t^2/4 ∧ H (y K) = u^2*c*t^3/2 := by
  have h₁ : AtIndex (side 20 P) (y K^2*side 25 Q) 20 16 0 (M (y K^2)) := by
    simpa only [pow_one] using read_weight (p := 1) (j := 2) (k := 0) h.first h.second
      (i := 6) (v := M (y K^2)) (by simpa only [pow_one] using h.six (y K^2)) (by decide)
      rfl (by decide)
  have h₂ := read_weight (p := 2) (j := 1) (k := 0) h.first h.second
    (i := 9) (v := H (y K)) (by simpa only [pow_one] using h.nine (y K)) (by decide)
    rfl (by decide)
  have hu := g.unit
  constructor
  · obtain ⟨l,hl⟩ := jet_exists (f := f₀) 1 3 (by decide : 0 < 4) g.jet.base
    obtain ⟨U,hU,hV,hW⟩ := h₁.read_zero (by decide) (by decide) g.da
    rw [map_mul,map_pow,border_y] at hW
    have hv := Amplitude.of_lead g.da (by decide) hU hV hW
    have he := g.amplitude (w := 2) (p := 1) (by decide : 0 < 1) (by decide : 0 < 2)
      (by decide) rfl rfl (z := M (y K^2)) (by simpa only [pow_one] using hv) hl
    rw [he,(ha.fourth hl).2]
    field_simp
  obtain ⟨l,hl⟩ := jet_exists (f := f₀) 2 4 (by decide : 0 < 4) g.jet.base
  have hd : (border ((side 20 P)^2)).natDegree = 40 := by rw [map_pow,natDegree_pow,g.da]
  obtain ⟨U,hU,hV,hW⟩ := h₂.read_zero (by decide) (by decide) hd
  rw [map_mul,map_pow,map_pow,border_y] at hW
  rw [map_pow] at hW hd hV
  have hv := Amplitude.of_lead hd (by decide) hU hV hW
  have he := g.amplitude (w := 1) (p := 2) (by decide : 0 < 2) (by decide : 0 < 3)
    (by decide) rfl rfl hv hl
  rw [he,(ha.half hl).2.2]
  field_simp

theorem weight_signature (g : Data 4 5 4 3 12 1 P Q R f J) (hz : f.rootMultiplicity z = 5)
    (hT : f = (X-C z)^5*T) (h : BranchRows (center z P) (center z Q) L M H) :
    Signature (T.eval z) (4*J) (M (y K^2)) (H (y K)) := by
  obtain ⟨f₀,g₀,a,c,d,e,t,ha,hb⟩ := angular g hz hT
  rw [(h.measure ha hb).1,(h.measure ha hb).2]
  exact signature ha hb

theorem PairRows.symmetric (h : PairRows P Q R f J t L M H U V W) :
    H 1 = 0 ∧ ∃ (T : K[X]) (b : K), f = X^5*T ∧ 5*b^3+6*b^2+20*b+120 = 0 ∧
      t*(derivative T).eval 0 = -(5+b)*T.eval 0 := by
  obtain ⟨S,hS⟩ := h.data.clock
  obtain ⟨F,G,hF,hd,hl,hf,hg⟩ := factor_clock hS h.data.monic h.data.degree
    h.tn h.left h.right h.rest
  have h₀ : f = (X-C 0)^5*((X-C t)^5*F) := by rw [hf,map_zero,sub_zero,mul_pow,mul_assoc]
  have h₁ : f = (X-C t)^5*(X^5*F) := by rw [hf]; ring
  have hA := weight_signature h.data h.left h₀ h.zero
  have hB := weight_signature h.data h.right h₁ h.other
  simp only [eval_mul,eval_pow,eval_sub,eval_C,eval_X,zero_sub] at hA hB
  obtain ⟨he,b,hb,hb'⟩ := hg.symmetric hd hl (mul_ne_zero (by norm_num) h.data.jn)
    hA hB h.leading.1
  rw [map_zero,sub_zero] at h₀
  refine ⟨?_,_,b,h₀,hb,?_⟩
  · have hz := h.squared.2
    rw [he,zero_add] at hz
    simpa [(mul_eq_zero.mp hz).resolve_left h.tn] using h.squared.1
  simpa using hb'

end J2.FivePair
