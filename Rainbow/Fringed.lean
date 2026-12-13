import Rainbow.OrderFour
import Rainbow.Examples

open Finset Filter
namespace Rainbow.Nested
variable {W V C : Type*} [DecidableEq W] {X : Finset W} {G : W → W → Prop}
  {j : Fin 9 → W} {c : V → V → C} {h k : ℕ} {S : Finset V}

noncomputable def base (j : Fin 9 → W) := (univ : Finset (Fin 9)).image j
noncomputable def edges (j : Fin 9 → W) := line.image (Prod.map j j)

def Extension (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ j : Fin 9 → W, ∃ E, Function.Injective j ∧
    ForestOver (base j) (edges j) X E ∧ Graph.Covers G X E

lemma base_mem (j : Fin 9 → W) (x : Fin 9) : j x ∈ base j :=
  mem_image_of_mem _ (mem_univ _)

lemma base_info (ij : Function.Injective j) :
    (edges j).card ≤ 2*(base j).card ∧
    (∀ e ∈ edges j, e.1 ∈ base j ∧ e.2 ∈ base j) ∧ Graph.Oriented (edges j) := by
  refine ⟨?_,?_,?_⟩
  · have eq : (base j).card = 9 := by
      rw [base,card_image_of_injective _ ij,card_univ,Fintype.card_fin]
    exact card_image_le.trans (by rw [eq,show line.card = 12 by decide];decide)
  · intro e he
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp he
    exact ⟨base_mem j x,base_mem j y⟩
  intro x y xy yx
  obtain ⟨⟨a,b⟩,ab,h1⟩ := mem_image.mp xy
  obtain ⟨⟨d,e⟩,de,h2⟩ := mem_image.mp yx
  simp only [Prod.map_apply,Prod.mk.injEq] at h1 h2
  have da := ij (h2.1.trans h1.2.symm)
  have eb := ij (h2.2.trans h1.1.symm)
  subst d e
  exact cert.2 _ _ ab de


lemma restrict (p : Extension X G) (cp : Graph.Copy c X G) :
    Graph.Copy c (range (2*4+1)) (ChainRate.loose 4) := by
  obtain ⟨j,E,ij,t,cov⟩ := p
  obtain ⟨f,inj,ok⟩ := cp
  have mem (i) := t.mono.1 (base_mem j i)
  have edge (x y : Fin 9) (xy : Four x y) : G (j x) (j y) := by
    have lift (a b : Fin 9) (e : (a,b) ∈ line) : (j a,j b) ∈ E :=
      t.mono.2 (mem_image_of_mem (Prod.map j j) e)
    apply ((cov _ _).mp _).2.2
    exact ((cert.1 _ _).mpr ⟨mem_univ _,mem_univ _,xy⟩).imp (lift x y) (lift y x)
  apply transfer
  refine ⟨f ∘ j,fun _ _ _ _ eq => ij (inj (mem _) (mem _) eq),?_⟩
  intro x _ y _ xy u _ v _ uv eq
  exact (ok _ (mem x) _ (mem y) (edge _ _ xy) _ (mem u) _ (mem v) (edge _ _ uv) eq).imp
    (fun e => ⟨ij e.1,ij e.2⟩) (fun e => ⟨ij e.1,ij e.2⟩)

lemma trees [DecidableEq V] [DecidableEq C] (p : Extension X G)
    (sc : ∀ x y, c x y = c y x) (size : 2*X.card ≤ h)
    (l : Link c (layer c h S h) (roots c (layer c h S h))) :
    Graph.Copy c X G := by
  obtain ⟨j,E,ij,t,cov⟩ := p
  obtain ⟨few,prev,ori⟩ := base_info ij
  obtain ⟨v,loc,vi,ei⟩ := place l
  let f := Function.extend j v (fun _ => v 0)
  have read (i : Fin 9) : f (j i) = v i := ij.extend_apply _ _ _
  have pl : Placed c (layer c h S h) (base j) (edges j) := by
    refine ⟨f,?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      rw [read];exact loc _ (mem_univ _)
    · intro x hx y hy eq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨r,_,rfl⟩ := mem_image.mp hy
      rw [read,read] at eq
      exact congrArg j (vi (mem_univ _) (mem_univ _) eq)
    intro x hx y hy eq
    obtain ⟨⟨i,r⟩,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨a,u⟩,ha,rfl⟩ := mem_image.mp hy
    simp only [tint,Prod.map_apply,read] at eq
    exact congrArg (Prod.map j j) (ei hi ha eq)
  obtain ⟨g,_,vg,eg⟩ := fringe_layers t few prev pl ⟨_,loc 0 (mem_univ _)⟩ 0 (by omega)
  exact (Graph.copy_iff cov (t.orient few prev ori) sc).mpr ⟨g,vg,eg⟩

theorem extension_order (p : Extension X G) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal X G k n} N ∧
      (k:ℝ)^((6:ℝ)/5) / L < N ∧ (N:ℝ) ≤ 201*(k:ℝ)^((6:ℝ)/5) := by
  let h := 2*X.card+3
  let P := factor h
  have pf : 1 ≤ P := by unfold P factor;omega
  refine ⟨(2*P)^6,by positivity,?_⟩
  filter_upwards [rounding P pf,eventually_ge_atTop 1] with k par hk
  obtain ⟨r,rp,f,n,u⟩ := par
  obtain ⟨e,s,_,force⟩ := forceAt h (by unfold h;omega) rp f n
  obtain ⟨T,a,b⟩ := upper hk (show 4 ≤ 4 from le_rfl)
  have g : Graph.Universal X G k T := by
    intro n hn w sum
    obtain ⟨c,sc,m,no⟩ := a.1 n hn w sum
    exact ⟨c,sc,m,fun cp => no (restrict p cp)⟩
  classical
  have ex : ∃ N, Graph.Universal X G k N := ⟨T,g⟩
  have least := Nat.isLeast_find ex
  have less : r^6 < Nat.find ex := by
    by_contra! z
    obtain ⟨c,sc,m,no⟩ := least.1 _ z e s
    exact no (trees p sc (by unfold h;omega) (force c ⟨sc,m⟩))
  refine ⟨_,least,lt_of_le_of_lt ?_ (Nat.cast_lt.mpr less),(Nat.cast_le.mpr (least.2 g)).trans b⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < ↑((2*P)^6:ℕ)),mul_comm]
  exact u

theorem degree {m : ℕ} (hm : 1 ≤ m) [DecidableRel (ChainRate.loose m)] :
    ChainRate.DegTwo (range (2*m+1)) (ChainRate.loose m) := by
  constructor
  · intro T _ ne
    let v := T.min' ne
    refine ⟨v,T.min'_mem ne,?_⟩
    have sub : T.filter (ChainRate.loose m v) ⊆ {v+1,v+2} := by
      intro w hw
      obtain ⟨tw,a,i,_,r⟩ := mem_filter.mp hw
      have low : v ≤ w := T.min'_le _ tw
      simp only [mem_insert,mem_singleton]
      omega
    exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))
  refine ⟨range 3,range_mono (by omega),⟨0,by simp⟩,?_⟩
  intro a ha
  have sub : (range 3).erase a ⊆ (range 3).filter (ChainRate.loose m a) := by
    intro b hb
    obtain ⟨n,b3⟩ := mem_erase.mp hb
    exact mem_filter.mpr ⟨b3,n.symm,0,hm,Nat.zero_le _,Nat.le_of_lt_succ (mem_range.mp ha),
      Nat.zero_le _,Nat.le_of_lt_succ (mem_range.mp b3)⟩
  exact le_trans (by rw [card_erase_of_mem ha,card_range]) (card_le_card sub)
end Rainbow.Nested
