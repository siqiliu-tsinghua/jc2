module

public import J2.DoubleNine.Opening
public import J2.OneNinetySix.Reverse
public import J2.Poles.EqualPair

/-! # Retaining the two orbits and the clock in the ramified chart -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open MvPolynomial Cover OneForty Residue Sixfold OneNinetySix

variable {K : Type*} [Field K] {P Q H : Plane K} {z a t b c d J : K}

structure Input (P Q : Plane K) (L : Polynomial K) (a t b c d J : K) : Prop where
  left : OneNinetySix.Side P 9 a t b c d
  right : OneNinetySix.Side Q 12 a t b c d
  an : a ≠ 0
  jn : J ≠ 0
  eqn : localJac 63 84 P Q = C J*x K^142
  marks : ∃ u v : K, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
    L = (Polynomial.X-Polynomial.C u)*(Polynomial.X-Polynomial.C v)
  clock : ∃ S, Clock 11 3 (Polynomial.X * Polynomial.expand K 4 L) S 1
  top : ∃ α : K, α ≠ 0 ∧ border (Cluster.focus 9 4 27 (near a t b P)) =
    Polynomial.C α*(Polynomial.X * Polynomial.expand K 4 L)^3
  next : ∃ β : K, β ≠ 0 ∧ border (Cluster.focus 9 4 36 (near a t b Q)) =
    Polynomial.C β*(Polynomial.X * Polynomial.expand K 4 L)^4

variable [CharZero K] {L : Polynomial K}

open Polynomial Opposite in
omit [CharZero K] in
theorem positions [IsAlgClosed K] {f : Polynomial K} (ho : Orbits f L 4 1)
    (hm : f.Monic) (hl : masses L = [1,1]) :
    ∃ u v : K, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      L = (Polynomial.X-Polynomial.C u)*(Polynomial.X-Polynomial.C v) := by
  have hm' : L.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp] at hm
    exact hm
  have hd' : L.natDegree = 1+1 := by rw [← masses_total,hl]; decide
  obtain ⟨a,b,hab,ha,hb,hL⟩ := Poles.equal_pair hm' hd' (by decide) (by
    intro z hz
    have he := (masses_mem L).mpr ⟨z,(GD.root_mem ho.ne).mpr hz,rfl⟩
    simpa [hl] using he)
  rw [pow_one,pow_one] at hL
  exact ⟨a,b,by rintro rfl; apply ho.nz; simp [hL],
    by rintro rfl; apply ho.nz; simp [hL],hab,hL⟩

theorem input [IsAlgClosed K] (h : Branch P Q H z 84 3 4 63 21 7 2 21 5 9) :
    ∃ (U V : Plane K) (a t b c d J : K), ∃ L, Input U V L a t b c d J := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by norm_num; intros; omega) (R := fun F G => ∃ p q, RegularAt F 63 p q ∧ RegularAt G 84 p q)
    (fun v w => ⟨0,0,originalAt h.leading_left.bound v,originalAt h.leading_right.bound w⟩)
    (by
      rintro F G l w hl ⟨c,d,hF,hG⟩ hw
      exact ⟨_,_,hF.shift hl hw,hG.shift hl hw⟩)
  obtain ⟨a,ha,hz,F,G,S,L,path,h',tie,cut,s,ho,hl⟩ := has_branch h g
  have hh := g.chart hz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,_,_,_,_,hf⟩ := h'.split_coordinates tie cut s
  obtain ⟨t,b,rfl,rfl⟩ := Sixfold.quadratic path tie (by decide)
  rw [at_center,at_center] at tie s
  obtain ⟨hm,_,hp,hq⟩ := s.normalized tie
  have hc := hf.clock
  rw [ho.split,pow_one] at hc hp hq
  refine ⟨U,V,a,t,b,c,d,J,L,⟨⟨g.left,g.first⟩,h₁,?_,tie.first⟩,
    ⟨⟨g.right,g.second⟩,h₂,?_,tie.second⟩,ha,g.axis.jn,g.axis.equation,
    positions ho hm hl,hc,hp,hq⟩
  · rw [← at_center]; exact hh.first.shift (by simp)
  · rw [← at_center]; exact hh.second.shift (by simp)

theorem Input.source (g : Input P Q L a t b c d J) :
    jac (result a t b 9 P) (result a t b 12 Q) = C (-J/(2:ℕ))*offset a b := by
  have hh := g.left.cover.source g.right.cover (by decide) g.eqn (j := 1) rfl
  have hc : jac (x K+C t) (offset a b) = 1 := by simp [jac,OneForty.offset,x,y]
  rw [result,result,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y]

end J2.DoubleNine
