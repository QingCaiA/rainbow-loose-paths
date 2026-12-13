import Rainbow.UpperPath
open Finset Filter
namespace Rainbow.Nested

variable {W V C : Type*} {X : Finset W} {G : W → W → Prop} {k : ℕ}

def Spine (X : Finset W) (G : W → W → Prop) (f : Fin 7 → W) :=
  Function.Injective f ∧ (∀ x, f x ∈ X) ∧ ∀ x y, Graph.Chain x y → G (f x) (f y)

def Shared (X : Finset W) (G : W → W → Prop) : Prop :=
  ∀ f g, Spine X G f → Spine X G g →
    (f 2 = g 2 ∧ f 4 = g 4) ∨ (f 2 = g 4 ∧ f 4 = g 2)

theorem common [Fintype V] {c : V → V → C} {j : C} {Y : Finset V} {p : V → C}
    (mark : Mark c univ Y j p) (cp : Graph.Copy c X G) : Shared X G := by
  obtain ⟨u,inj,e⟩ := cp
  have central (f : Fin 7 → W) (s : Spine X G f) : c (u (f 2)) (u (f 4)) = j := by
    obtain ⟨i,a,b⟩ := s
    have ne {x y : Fin 7} (r : x ≠ y) : u (f x) ≠ u (f y) :=
      fun q => r (i (inj (a _) (a _) q))
    have diff (x y r t : Fin 7) (xy : Graph.Chain x y) (rt : Graph.Chain r t)
        (d : ¬((x=r ∧ y=t) ∨ (x=t ∧ y=r))) :
        c (u (f x)) (u (f y)) ≠ c (u (f r)) (u (f t)) := fun q =>
      d ((e _ (a x) _ (a y) (b x y xy) _ (a r) _ (a t) (b r t rt) q).imp
        (fun z => ⟨i z.1,i z.2⟩) (fun z => ⟨i z.1,i z.2⟩))
    have blade (x y z : Fin 7) (xy : Graph.Chain x y) (xz : Graph.Chain x z)
        (yz : Graph.Chain y z) : Blade c univ (u (f x)) (u (f y),u (f z)) := by
      have a := xy.1
      have b := xz.1
      have d := yz.1
      exact ⟨mem_univ _,mem_univ _,ne a,ne b,ne d,diff _ _ _ _ xy xz (by tauto),
        diff _ _ _ _ xy yz (by tauto),diff _ _ _ _ xz yz (by tauto)⟩
    have joint (x y z r t : Fin 7) (xy : Graph.Chain x y) (xz : Graph.Chain x z)
        (yz : Graph.Chain y z) (xr : Graph.Chain x r) (xt : Graph.Chain x t)
        (rt : Graph.Chain r t) (dis : y ≠ r ∧ y ≠ t ∧ z ≠ r ∧ z ≠ t) : u (f x) ∈ Y := by
      by_contra out
      have aa := mark.out _ (mem_univ _) out _ _ (blade _ _ _ xy xz yz)
      have bb := mark.out _ (mem_univ _) out _ _ (blade _ _ _ xr xt rt)
      have m := xr.1
      have n := xt.1
      rcases aa with l|l <;> rcases bb with q|q
      · exact diff _ _ _ _ xy xr (by tauto) (l.trans q.symm)
      · exact diff _ _ _ _ xy xt (by tauto) (l.trans q.symm)
      · exact diff _ _ _ _ xz xr (by tauto) (l.trans q.symm)
      · exact diff _ _ _ _ xz xt (by tauto) (l.trans q.symm)
    have l := joint 2 0 1 4 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have r := joint 4 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    exact mark.hub _ l _ r _ (blade 2 4 3 (by decide) (by decide) (by decide))
  intro f g a b
  exact e _ (a.2.1 2) _ (a.2.1 4) (a.2.2 2 4 (by decide)) _ (b.2.1 2) _ (b.2.1 4)
    (b.2.2 2 4 (by decide)) ((central f a).trans (central g b).symm)

theorem split_spines (hk : 1 ≤ k) (p : ¬Shared X G) :
    ∃ N : ℕ, IsLeast {n | Graph.Universal X G k n} N ∧ (N:ℝ) ≤ 201*sixth k := by
  classical
  have up : Graph.Universal X G k ⌈200*sixth k⌉₊ := by
    intro n hn e he
    obtain ⟨c,h,Y,j,r,m⟩ := marked hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
    exact ⟨c,h.1,h.2,fun a => p (common m a)⟩
  have ex : ∃ n, Graph.Universal X G k n := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have one : 1 ≤ sixth k := by
    rw [sixth_eq];exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (fifth_one hk)
  have h : (Nat.find ex : ℝ) ≤ ↑⌈200*sixth k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 200*sixth k)]
end Rainbow.Nested
