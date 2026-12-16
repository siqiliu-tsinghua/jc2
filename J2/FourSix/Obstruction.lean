module

public import J2.FourSix.Cube
public import J2.FourSix.Lower

/-! # The quadratic has weight ten and forces the impossible cubic -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V T R : Plane K} {z b J : K} {f g : K[X]}
  {m n q : ℕ}
  {D E L : Plane K} {p γ : K}

variable [CharZero K]

theorem Reduction.peak (h : Reduction P E R D L) :
    ∃ m : ℕ, ∃ V : Plane K, m ≤ 10 ∧ zoom 5 1 D = x K^m*V ∧ border V ≠ 0 ∧
      ((m < 10 ∧ (border V).natDegree < 2) ∨
        (m = 10 ∧ ∃ k : K, k ≠ 0 ∧ border V = C k*X^2)) := by
  have hn : D ≠ 0 := by
    intro hz
    have ht := congrArg border h.eqn
    rw [hz] at ht
    simp only [map_add,map_mul,map_pow,border_x,zero_pow (by decide : 34 ≠ 0),
      zero_pow (by decide : 15 ≠ 0),zero_mul,mul_zero,add_zero,zero_add,map_ofNat] at ht
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 h.nz) ht
  obtain ⟨A,g,hg⟩ := layer_exists 5 1 0 hn
  obtain ⟨i,hi,he⟩ := hg.top.realized
  have hd := h.deg i hi
  rw [wt_inward] at he
  rw [wt_dir,dir_one] at hd
  let m := (-A).toNat
  have hm : A-1*0 = -(m:ℤ) := by unfold m; omega
  have hr := hg.row
  have hb := hg.top.bound
  rw [hm] at hr hb
  obtain ⟨V,hV,hv⟩ := zoom_row hb hr
  refine ⟨m,V,by omega,hV,hv.trans_ne (hg.ne (by decide)),?_⟩
  rw [hv]
  rcases lt_or_eq_of_le (show m ≤ 10 by omega) with ht|ht
  · have := profile_degree hg
    exact .inl ⟨ht,by omega⟩
  have hw : MonoAt (face (inward 5 1) (-(m:ℤ)) D) 0 2 := by
    apply monoAt_of_unique (hm ▸ hg.top.ne)
    intro j hj
    obtain ⟨hj,hw⟩ := mem_face_iff.mp hj
    have h' := h.deg j hj
    rw [wt_inward] at hw
    rw [wt_dir,dir_one] at h'
    exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
  obtain ⟨k,hk,hk'⟩ := hw
  exact .inr ⟨ht,k,hk,by rw [← hr,hk']; simp⟩

omit [CharZero K] in
theorem Reduction.cube (h : Reduction P E R D L) (hm : m ≤ 10)
    (hv : zoom 5 1 D = x K^m*V)
    (hp : zoom 5 1 P = x K^20*U) (he : zoom 5 1 E = x K^15*T)
    (hb : border U = C p*(X+C b)^4) (ht : border T = C γ*(X+C b)^3) :
    ∃ g : K[X], g^3 = C (-16*p)*(X+C b)^4*border V +
      0^(10-m)*(C (64*γ)*(X+C b)^3) := by
  have hs := congrArg (zoom 5 1) h.eqn
  have hx : zoom 5 1 (x K) = x K := by simp [zoom]
  simp only [map_add,map_mul,map_pow,map_ofNat,hx,hp,he,hv] at hs
  have hc : (2*zoom 5 1 R)^3 = x K^(20+m)*(-16*U*V+x K^(10-m)*(64*T-x K^4*zoom 5 1 L)) := by
    rw [mul_add (x K^(20+m)),← mul_assoc (x K^(20+m)) (x K^(10-m)),← pow_add,
      show 20+m+(10-m) = 30 by omega,pow_add]
    linear_combination hs
  obtain ⟨g,hg⟩ := cube_row hc
  refine ⟨g,?_⟩
  rw [← hg]
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,hb,ht,border_x,
    zero_pow (by decide : 4 ≠ 0),zero_mul,sub_zero]
  ring

theorem Frame.impossible [IsAlgClosed K] (h : Frame P Q f b J) : False := by
  obtain ⟨A,B,N,d,hs,he,hj⟩ := h.normalize
  obtain ⟨T,R,hp,ht,hr,hT,hR⟩ := hs.common
  obtain ⟨D,L,hD⟩ := reduce hs hp ht hr hT hR he
  obtain ⟨P₀,E₀,p,γ,hn,h₀,h₁,h₂,h₃⟩ := hs.zoomed hj
  obtain ⟨m,V,hm,hv,hv',hpeak⟩ := hD.peak
  obtain ⟨g,hg⟩ := hD.cube hm hv h₀ h₁ h₂ h₃
  have ha : -16*p ≠ 0 := mul_ne_zero (by norm_num) hn
  rcases hpeak with ⟨hlt,hdeg⟩|⟨rfl,k,hk,hk'⟩
  · rw [zero_pow (by omega : 10-m ≠ 0),zero_mul,add_zero] at hg
    exact small_row ha hv' hdeg hg
  rw [hk',Nat.sub_self,pow_zero,one_mul] at hg
  apply shifted_cube (f := g) (c := 64*γ) (mul_ne_zero ha hk) h.bn
  rw [map_mul C (-16*p)]
  linear_combination hg

end J2.FourSix
