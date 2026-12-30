module

public import HigherToposTheory.Chapter1.ReedyStage.Filtration
public import HigherToposTheory.Chapter1.ReedyStage.Words
import all HigherToposTheory.Chapter1.ReedyStage.Filtration
import all HigherToposTheory.Chapter1.ReedyStage.Words

/-!
# Simplex lifts for the successor attachment

The trace recovers the word and its copies. The maps to and from the neighboring copies recover the factorization objects and both of their legs.
-/

@[expose] public section

section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

section
variable {n : ℕ} (σ : ComposableArrows (F.Stage β) n) (p : Fin (n + 1) → Prop)

/-- Restrict a chain to a segment lying after an anchor, retaining the maps from that anchor. -/
def chainUnderAnchor (a : Fin (n + 1)) (ha : σ.obj a = F.stageStar β)
    (h : ∀ i : Subtype p, a ≤ i.1) : Subtype p ⥤ Under (F.stageStar β) where
  obj i := Under.mk (eqToHom ha.symm ≫ σ.map (homOfLE (h i)))
  map {i j} k := Under.homMk (σ.map (homOfLE (leOfHom k))) (by
    change (eqToHom ha.symm ≫ σ.map (homOfLE (h i))) ≫ σ.map (homOfLE (leOfHom k)) =
      eqToHom ha.symm ≫ σ.map (homOfLE (h j))
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl)
  map_id _ := Under.UnderMorphism.ext (σ.map_id _)
  map_comp _ _ := Under.UnderMorphism.ext (σ.map_comp _ _)

/-- Restrict a chain to an earlier segment, retaining the maps into the later anchor. -/
def incomingChainAt (a : Fin (n + 1)) (ha : σ.obj a = F.stageStar β)
    (h : ∀ i : Subtype p, i.1 ≤ a) (hp : ∀ i : Subtype p, σ.obj i.1 ≠ F.stageStar β) :
    Subtype p ⥤ F.Incoming β where
  obj i := ⟨Over.mk ((σ.map (homOfLE (h i)) ≫ eqToHom ha).hom),
    F.earlier_of_ne_stageStar β _ (hp i)⟩
  map {i j} k := ObjectProperty.homMk (Over.homMk (σ.map (homOfLE (leOfHom k))).hom (by
    change (σ.map (homOfLE (leOfHom k)) ≫ σ.map (homOfLE (h j)) ≫ eqToHom ha).hom =
      (σ.map (homOfLE (h i)) ≫ eqToHom ha).hom
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl))
  map_id i := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (congrArg (fun f : σ.obj i.1 ⟶ σ.obj i.1 ↦ f.hom) (σ.map_id i.1)))
  map_comp {i _ j} k l := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (congrArg (fun f : σ.obj i.1 ⟶ σ.obj j.1 ↦ f.hom)
      (σ.map_comp (homOfLE (leOfHom k)) (homOfLE (leOfHom l)))))

/-- Restrict a chain to an earlier-object segment following its final adjoined block. -/
def outgoingChainAt (a : Fin (n + 1)) (ha : σ.obj a = F.stageStar β)
    (h : ∀ i : Subtype p, a ≤ i.1) (hp : ∀ i : Subtype p, σ.obj i.1 ≠ F.stageStar β) :
    Subtype p ⥤ F.Outgoing β where
  obj i := ⟨Under.mk ((eqToHom ha.symm ≫ σ.map (homOfLE (h i))).hom),
    F.earlier_of_ne_stageStar β _ (hp i)⟩
  map {i j} k := ObjectProperty.homMk (Under.homMk (σ.map (homOfLE (leOfHom k))).hom (by
    change ((eqToHom ha.symm ≫ σ.map (homOfLE (h i))) ≫ σ.map (homOfLE (leOfHom k))).hom =
      (eqToHom ha.symm ≫ σ.map (homOfLE (h j))).hom
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl))
  map_id i := ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
    (congrArg (fun f : σ.obj i.1 ⟶ σ.obj i.1 ↦ f.hom) (σ.map_id i.1)))
  map_comp {i _ j} k l := ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
    (congrArg (fun f : σ.obj i.1 ⟶ σ.obj j.1 ↦ f.hom)
      (σ.map_comp (homOfLE (leOfHom k)) (homOfLE (leOfHom l)))))

private theorem chainUnderAnchor_change_obj {a b : Fin (n + 1)} (hab : a ≤ b)
    (ha : σ.obj a = F.stageStar β) (hb : σ.obj b = F.stageStar β)
    (h : ∀ i : Subtype p, b ≤ i.1) (i : Subtype p) :
    (F.chainUnderAnchor β σ p a ha (fun i ↦ hab.trans (h i))).obj i =
      (F.chainUnderAnchor β σ p b hb h ⋙ Under.map (ReedyStage.vertexEndo σ hab ha hb)).obj i := by
  apply congrArg Under.mk
  change eqToHom ha.symm ≫ σ.map (homOfLE (hab.trans (h i))) =
    ReedyStage.vertexEndo σ hab ha hb ≫ eqToHom hb.symm ≫ σ.map (homOfLE (h i))
  simp only [ReedyStage.vertexEndo, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← CategoryTheory.Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reanchoring at the next adjoined block changes the under diagram by precomposition
with the original composite between the anchors. -/
theorem chainUnderAnchor_change {a b : Fin (n + 1)} (hab : a ≤ b)
    (ha : σ.obj a = F.stageStar β) (hb : σ.obj b = F.stageStar β)
    (h : ∀ i : Subtype p, b ≤ i.1) :
    F.chainUnderAnchor β σ p a ha (fun i ↦ hab.trans (h i)) =
      F.chainUnderAnchor β σ p b hb h ⋙ Under.map (ReedyStage.vertexEndo σ hab ha hb) := by
  refine CategoryTheory.Functor.ext (h_obj := F.chainUnderAnchor_change_obj β σ p hab ha hb h) ?_
  intro i j k
  apply Under.UnderMorphism.ext
  simp only [Under.comp_right, Under.eqToHom_right]
  change σ.map (homOfLE (leOfHom k)) = eqToHom rfl ≫ σ.map (homOfLE (leOfHom k)) ≫ eqToHom rfl
  simp

end
end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join

namespace HigherToposTheory.ReedyStage

theorem functorMap_eq_of_eq {I C : Type*} [Category* I] [Category* C]
    {G H : I ⥤ C} (e : G = H) {i j : I} (f : i ⟶ j) :
    G.map f = eqToHom (congrArg (fun T ↦ T.obj i) e) ≫ H.map f ≫
      eqToHom (congrArg (fun T ↦ T.obj j) e).symm := by
  subst H
  simp

end HigherToposTheory.ReedyStage

namespace HigherToposTheory.ReedyCategory.GoodFiltration

open ReedyStage

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

set_option backward.isDefEq.respectTransparency false in
/-- Extend a lift of the anchored word tail to the whole word cell by recovering the incoming
slice chain before the first adjoined vertex. -/
noncomputable def wordLiftOfTail {n : ℕ} (σ : ComposableArrows (F.Stage β) n)
    (fs : List (F.Endo β)) (a : Fin (n + 1)) (ha : σ.obj a = F.stageStar β)
    (hp : ∀ i, i < a → σ.obj i ≠ F.stageStar β)
    (T : {i : Fin (n + 1) // ¬ i < a} ⥤ F.wordTail β fs)
    (hT : T ⋙ F.wordTailFunctor β fs =
      F.chainUnderAnchor β σ (fun i ↦ ¬ i < a) a ha (fun i ↦ le_of_not_gt i.2)) :
    {s : ComposableArrows (F.WordSource β fs) n // s ⋙ F.wordFunctor β fs = σ} := by
  let p := fun i : Fin (n + 1) ↦ i < a
  let hp' {i j : Fin (n + 1)} (hij : i ≤ j) (hj : p j) : p i := lt_of_le_of_lt hij hj
  let L := F.incomingChainAt β σ p a ha (fun i ↦ i.2.le) (fun i ↦ hp i.1 i.2)
  let A := F.chainUnderAnchor β σ (fun i ↦ ¬ i < a) a ha (fun i ↦ le_of_not_gt i.2)
  let G := F.wordFunctor β fs
  have hL (i : Subtype p) : G.obj (Join.left (L.obj i)) = σ.obj i.1 := rfl
  have eR (i : {i : Fin (n + 1) // ¬ i < a}) :
      (F.wordTailFunctor β fs).obj (T.obj i) = A.obj i :=
    congrArg (fun U ↦ U.obj i) hT
  have hR (i : {i : Fin (n + 1) // ¬ i < a}) :
      G.obj (Join.right (T.obj i)) = σ.obj i.1 := congrArg Under.right (eR i)
  refine ⟨joinCut p hp' L T, joinCut_comp_eq p hp' L T G σ hL hR ?_ ?_ ?_⟩
  · intro i j k
    change σ.map (homOfLE (leOfHom k)) = eqToHom rfl ≫ σ.map (homOfLE (leOfHom k)) ≫ eqToHom rfl
    simp
  · intro i j k
    have e := congrArg (fun f ↦ f.right) (functorMap_eq_of_eq hT k)
    simp only [Under.comp_right, Under.eqToHom_right] at e
    exact e
  · intro i j k
    have he := Under.w (eqToHom (eR j))
    have e : ((F.wordTailFunctor β fs).obj (T.obj j)).hom ≫ eqToHom (hR j) =
        eqToHom ha.symm ≫ σ.map (homOfLE (le_of_not_gt j.2)) := by
      rw [Under.eqToHom_right] at he
      exact he
    change (σ.map (homOfLE i.2.le) ≫ eqToHom ha) ≫
      ((F.wordTailFunctor β fs).obj (T.obj j)).hom = eqToHom rfl ≫ σ.map k ≫ eqToHom (hR j).symm
    rw [← cancel_mono (eqToHom (hR j))]
    simp only [Category.assoc, eqToHom_refl, eqToHom_trans, Category.comp_id, Category.id_comp]
    rw [e, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← CategoryTheory.Functor.map_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Lift the last adjoined block and its outgoing slice into the empty word tail. -/
noncomputable def wordTailLiftNil {n : ℕ} (σ : ComposableArrows (F.Stage β) n)
    (a b : Fin (n + 1)) (ha : σ.obj a = F.stageStar β)
    (hblock : ∀ i, a ≤ i → i ≤ b → σ.obj i = F.stageStar β)
    (hid : ∀ (i : Fin (n + 1)) (hai : a ≤ i) (hib : i ≤ b),
      eqToHom ha.symm ≫ σ.map (homOfLE hai) = eqToHom (hblock i hai hib).symm)
    (hafter : ∀ i, b < i → σ.obj i ≠ F.stageStar β) :
    {T : {i : Fin (n + 1) // a ≤ i} ⥤ F.wordTail β [] //
      T ⋙ F.wordTailFunctor β [] =
        F.chainUnderAnchor β σ (fun i ↦ a ≤ i) a ha (fun i ↦ i.2)} := by
  let I := {i : Fin (n + 1) // a ≤ i}
  let p : I → Prop := fun i ↦ i.1 ≤ b
  let hp {i j : I} (hij : i ≤ j) (hj : p j) : p i := le_trans hij hj
  let L := (CategoryTheory.Functor.const (Subtype p)).obj (ULift.up (0 : Fin 1) : Star.{u})
  let E := F.outgoingChainAt β σ (fun i ↦ a ≤ i ∧ b < i) a ha
    (fun i ↦ i.2.1) (fun i ↦ hafter i.1 i.2.2)
  let Q : {i : I // ¬ p i} ⥤ {i : Fin (n + 1) // a ≤ i ∧ b < i} :=
    { obj := fun i ↦ ⟨i.1.1, i.1.2, lt_of_not_ge i.2⟩
      map := fun k ↦ homOfLE (leOfHom k) }
  let R₀ := Q ⋙ E
  let G : Join Star.{u} (F.Outgoing β) ⥤ Under (F.stageStar β) := F.wordTailFunctor β []
  let S := F.chainUnderAnchor β σ (fun i ↦ a ≤ i) a ha (fun i ↦ i.2)
  have hL (i : Subtype p) : G.obj (Join.left (L.obj i)) = S.obj i.1 := by
    change Under.mk (𝟙 (F.stageStar β)) = Under.mk (eqToHom ha.symm ≫ σ.map (homOfLE i.1.2))
    rw [hid i.1.1 i.1.2 i.2]
    have he {x : F.Stage β} (h : F.stageStar β = x) : Under.mk (𝟙 (F.stageStar β)) =
        Under.mk (eqToHom h) := by
      subst x
      rfl
    exact he _
  have hR (i : {i : I // ¬ p i}) : G.obj (Join.right (R₀.obj i)) = S.obj i.1 := rfl
  refine ⟨joinCut p hp L R₀, joinCut_comp_eq p hp L R₀ G S hL hR ?_ ?_ ?_⟩
  · intro i j k
    apply Under.UnderMorphism.ext
    simp only [Under.comp_right, Under.eqToHom_right]
    have hi := hblock i.1.1 i.1.2 i.2
    have hj := hblock j.1.1 j.1.2 j.2
    change 𝟙 (F.stageStar β) =
      eqToHom hi.symm ≫ σ.map (homOfLE (leOfHom k)) ≫ eqToHom hj
    have e := hid j.1.1 (i.1.2.trans (leOfHom k)) j.2
    rw [show σ.map (homOfLE (i.1.2.trans (leOfHom k))) =
        σ.map (homOfLE i.1.2) ≫ σ.map (homOfLE (leOfHom k)) from (σ.map_comp _ _),
      ← Category.assoc, hid i.1.1 i.1.2 i.2] at e
    simp [← Category.assoc, e]
  · intro i j k
    apply Under.UnderMorphism.ext
    simp only [Under.comp_right, Under.eqToHom_right]
    change σ.map (homOfLE (leOfHom k)) = eqToHom rfl ≫ σ.map (homOfLE (leOfHom k)) ≫ eqToHom rfl
    simp
  · intro i j k
    apply Under.UnderMorphism.ext
    simp only [Under.comp_right, Under.eqToHom_right]
    have hi := hblock i.1.1 i.1.2 i.2
    change eqToHom ha.symm ≫ σ.map (homOfLE j.1.2) =
      eqToHom hi.symm ≫ σ.map (homOfLE (leOfHom k)) ≫ eqToHom rfl
    rw [← hid i.1.1 i.1.2 i.2]
    simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    rw [← CategoryTheory.Functor.map_comp]
    rfl

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join

namespace HigherToposTheory.ReedyCategory.GoodFiltration

open ReedyStage

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

section
variable {n : ℕ} (σ : ComposableArrows (F.Stage β) n)
  (a b : Fin (n + 1)) (ha : σ.obj a = F.stageStar β) (hb : σ.obj b = F.stageStar β)

abbrev TailAt (a : Fin (n + 1)) := {i : Fin (n + 1) // a ≤ i}
abbrev HeadCut (a b : Fin (n + 1)) := {i : TailAt a // i.1 < b}
abbrev TailCut (a b : Fin (n + 1)) := {i : TailAt a // ¬ i.1 < b}

def headProjection : HeadCut a b ⥤ TailAt a where
  obj i := i.1
  map f := homOfLE (leOfHom f)

def tailProjection : TailCut a b ⥤ TailAt a where
  obj i := i.1
  map f := homOfLE (leOfHom f)

def tailInclusion : TailCut a b ⥤ TailAt b where
  obj i := ⟨i.1.1, le_of_not_gt i.2⟩
  map f := homOfLE (leOfHom f)

abbrev anchorUnder (a : Fin (n + 1)) (ha : σ.obj a = F.stageStar β) :=
  F.chainUnderAnchor β σ (fun i ↦ a ≤ i) a ha (fun i ↦ i.2)

set_option backward.isDefEq.respectTransparency false in
/-- Splice the first point and its following factorization gap onto the already lifted tail. -/
noncomputable def wordTailLiftCons (f : F.Endo β) (fs : List (F.Endo β)) (hab : a ≤ b)
    (hf : ReedyStage.vertexEndo σ hab ha hb = F.stageEndo β f)
    (L : HeadCut a b ⥤ Join Star.{u} (F.EarlierFactorization β f))
    (T : TailAt b ⥤ F.wordTail β fs)
    (hL₀ : (L ⋙ F.gapWithFirst β f) ⋙ Over.forget _ =
      headProjection a b ⋙ F.anchorUnder β σ a ha)
    (hT : T ⋙ F.wordTailFunctor β fs = F.anchorUnder β σ b hb)
    (hleg : ∀ i : HeadCut a b,
      eqToHom (congrArg (fun U ↦ (U.obj i).right) hL₀).symm ≫
          ((F.gapWithFirst β f).obj (L.obj i)).hom.right =
        σ.map (homOfLE i.2.le) ≫ eqToHom hb) :
    {S : TailAt a ⥤ F.wordTail β (f :: fs) //
      S ⋙ F.wordTailFunctor β (f :: fs) = F.anchorUnder β σ a ha} := by
  let p : TailAt a → Prop := fun i ↦ i.1 < b
  let hp {i j : TailAt a} (hij : i ≤ j) (hj : p j) : p i := lt_of_le_of_lt hij hj
  let Q := tailInclusion a b
  let U := Q ⋙ T
  let G : Join (Join Star.{u} (F.EarlierFactorization β f)) (F.wordTail β fs) ⥤
      Under (F.stageStar β) := F.wordTailFunctor β (f :: fs)
  let S := F.anchorUnder β σ a ha
  have hR₀ : ((U ⋙ F.wordTailFunctor β fs) ⋙ Under.map (F.stageEndo β f)) =
      tailProjection a b ⋙ S := by
    have hc := F.chainUnderAnchor_change β σ (fun i ↦ b ≤ i) hab ha hb (fun i ↦ i.2)
    rw [hf] at hc
    change (Q ⋙ (T ⋙ F.wordTailFunctor β fs)) ⋙ Under.map (F.stageEndo β f) = _
    rw [hT]
    exact congrArg (fun D ↦ Q ⋙ D) hc.symm
  have hL (i : HeadCut a b) : G.obj (Join.left (L.obj i)) = S.obj i.1 :=
    congrArg (fun U ↦ U.obj i) hL₀
  have hR (i : TailCut a b) : G.obj (Join.right (U.obj i)) = S.obj i.1 :=
    congrArg (fun U ↦ U.obj i) hR₀
  refine ⟨joinCut p hp L U, joinCut_comp_eq p hp L U G S hL hR ?_ ?_ ?_⟩
  · intro i j k
    exact functorMap_eq_of_eq hL₀ k
  · intro i j k
    exact functorMap_eq_of_eq hR₀ k
  · intro i j k
    have hTj := congrArg (fun D ↦ D.obj (Q.obj j)) hT
    have e := Under.w (eqToHom hTj)
    rw [Under.eqToHom_right] at e
    apply Under.UnderMorphism.ext
    simp only [Under.comp_right, Under.eqToHom_right]
    change ((F.gapWithFirst β f).obj (L.obj i)).hom.right ≫
      ((F.wordTailFunctor β fs).obj (T.obj (Q.obj j))).hom =
        eqToHom _ ≫ σ.map (homOfLE (leOfHom k)) ≫ eqToHom _
    have he : ((F.gapWithFirst β f).obj (L.obj i)).hom.right =
        eqToHom (congrArg (fun U ↦ (U.obj i).right) hL₀) ≫
          σ.map (homOfLE i.2.le) ≫ eqToHom hb := by
      rw [← hleg i, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [he, Category.assoc, Category.assoc]
    have e' : ((F.wordTailFunctor β fs).obj (T.obj (Q.obj j))).hom =
        eqToHom hb.symm ≫ σ.map (homOfLE (le_of_not_gt j.2)) ≫
          eqToHom (congrArg Under.right hTj).symm := by
      rw [← cancel_mono (eqToHom (congrArg Under.right hTj)), Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact e
    rw [e', ← Category.assoc (eqToHom hb), eqToHom_trans, eqToHom_refl, Category.id_comp]
    let eu : (G.obj (Join.left (L.obj i))).right = σ.obj i.1.1 :=
      congrArg Under.right (hL i)
    let ev : (G.obj (Join.right (U.obj j))).right = σ.obj j.1.1 :=
      congrArg Under.right (hR j)
    change eqToHom eu ≫ σ.map (homOfLE i.2.le) ≫
      σ.map (homOfLE (le_of_not_gt j.2)) ≫ eqToHom ev.symm =
        eqToHom eu ≫ σ.map (homOfLE (leOfHom k)) ≫ eqToHom ev.symm
    rw [← Category.assoc (σ.map _) (σ.map _), ← σ.map_comp]
    rfl

end
end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join

namespace HigherToposTheory.ReedyCategory.GoodFiltration

open ReedyStage

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

section
variable {n : ℕ} (σ : ComposableArrows (F.Stage β) n)
  (a c b : Fin (n + 1)) (ha : σ.obj a = F.stageStar β) (hb : σ.obj b = F.stageStar β)
  (hac : a ≤ c) (hcb : c < b)

abbrev GapCut (a c b : Fin (n + 1)) := {i : HeadCut a b // ¬ i.1.1 ≤ c}

def headUnder : HeadCut a b ⥤ Under (F.stageStar β) :=
  headProjection a b ⋙ F.anchorUnder β σ a ha

set_option backward.isDefEq.respectTransparency false in
def headGap (hgap : ∀ i, c < i → i < b → σ.obj i ≠ F.stageStar β) :
    GapCut a c b ⥤ F.EarlierFactorization β (vertexEndo σ (hac.trans hcb.le) ha hb).hom where
  obj i := F.gapAt β σ a b (hac.trans hcb.le) ha hb i.1.1.1 i.1.1.2 i.1.2.le
    (hgap i.1.1.1 (lt_of_not_ge i.2) i.1.2)
  map {i j} k := EarlierFactorization.homMk (σ.map (homOfLE (leOfHom k))).hom
    (congrArg (fun f : F.stageStar β ⟶ σ.obj j.1.1.1 ↦ f.hom) (by
      change (eqToHom ha.symm ≫ σ.map (homOfLE i.1.1.2)) ≫ σ.map (homOfLE (leOfHom k)) =
        eqToHom ha.symm ≫ σ.map (homOfLE j.1.1.2)
      rw [Category.assoc, ← Functor.map_comp]
      rfl))
    (congrArg (fun f : σ.obj i.1.1.1 ⟶ F.stageStar β ↦ f.hom) (by
      change σ.map (homOfLE (leOfHom k)) ≫ σ.map (homOfLE j.1.2.le) ≫ eqToHom hb =
        σ.map (homOfLE i.1.2.le) ≫ eqToHom hb
      rw [← Category.assoc, ← Functor.map_comp]
      rfl))
  map_id i := EarlierFactorization.hom_ext (congrArg (fun f : σ.obj i.1.1.1 ⟶ σ.obj i.1.1.1 ↦ f.hom)
    (σ.map_id i.1.1.1))
  map_comp {i _ j} k l := EarlierFactorization.hom_ext
    (congrArg (fun f : σ.obj i.1.1.1 ⟶ σ.obj j.1.1.1 ↦ f.hom) (σ.map_comp
      (homOfLE (leOfHom k)) (homOfLE (leOfHom l))))

set_option backward.isDefEq.respectTransparency false in
/-- Lift the first block and the following open gap, with the legs at the original anchors. -/
noncomputable def wordHeadLift
    (hblock : ∀ i, a ≤ i → i ≤ c → σ.obj i = F.stageStar β)
    (hid : ∀ i (hai : a ≤ i) (hic : i ≤ c),
      eqToHom ha.symm ≫ σ.map (homOfLE hai) = eqToHom (hblock i hai hic).symm)
    (hgap : ∀ i, c < i → i < b → σ.obj i ≠ F.stageStar β)
    (f : F.Endo β) (hf : (vertexEndo σ (hac.trans hcb.le) ha hb).hom = f) :
    {L : HeadCut a b ⥤ Join Star.{u} (F.EarlierFactorization β f) //
      ∃ hL : (L ⋙ F.gapWithFirst β f) ⋙ Over.forget _ = F.headUnder β σ a b ha,
        ∀ i : HeadCut a b,
          eqToHom (congrArg (fun U ↦ (U.obj i).right) hL).symm ≫
            ((F.gapWithFirst β f).obj (L.obj i)).hom.right =
            σ.map (homOfLE i.2.le) ≫ eqToHom hb} := by
  subst f
  let p : HeadCut a b → Prop := fun i ↦ i.1.1 ≤ c
  let hp : ∀ {i j : HeadCut a b}, i ≤ j → p j → p i := fun h hj ↦ le_trans h hj
  let L := (Functor.const (Subtype p)).obj (ULift.up (0 : Fin 1) : Star.{u})
  let T := F.headGap β σ a c b ha hb hac hcb hgap
  let f := (vertexEndo σ (hac.trans hcb.le) ha hb).hom
  let G := F.gapWithFirst β f ⋙ Over.forget _
  let S := F.headUnder β σ a b ha
  have hL (i : Subtype p) : G.obj (Join.left (L.obj i)) = S.obj i.1 := by
    change Under.mk (𝟙 (F.stageStar β)) =
      Under.mk (eqToHom ha.symm ≫ σ.map (homOfLE i.1.1.2))
    rw [hid i.1.1.1 i.1.1.2 i.2]
    have he {x : F.Stage β} (h : F.stageStar β = x) :
        Under.mk (𝟙 (F.stageStar β)) = Under.mk (eqToHom h) := by
      subst x
      rfl
    exact he _
  have hR (i : GapCut a c b) : G.obj (Join.right (T.obj i)) = S.obj i.1 := rfl
  have H := joinCut_comp_eq p hp L T G S hL hR
    (hl := by
      intro i j k
      apply Under.UnderMorphism.ext
      simp only [Under.comp_right, Under.eqToHom_right]
      have hi := hblock i.1.1.1 i.1.1.2 i.2
      have hj := hblock j.1.1.1 j.1.1.2 j.2
      change 𝟙 (F.stageStar β) =
        eqToHom hi.symm ≫ σ.map (homOfLE (leOfHom k)) ≫ eqToHom hj
      have e := hid j.1.1.1 (i.1.1.2.trans (leOfHom k)) j.2
      rw [show σ.map (homOfLE (i.1.1.2.trans (leOfHom k))) =
          σ.map (homOfLE i.1.1.2) ≫ σ.map (homOfLE (leOfHom k)) from (σ.map_comp _ _),
        ← Category.assoc, hid i.1.1.1 i.1.1.2 i.2] at e
      simp [← Category.assoc, e])
    (hr := by
      intro i j k
      apply Under.UnderMorphism.ext
      simp only [Under.comp_right, Under.eqToHom_right]
      change σ.map (homOfLE (leOfHom k)) =
        eqToHom rfl ≫ σ.map (homOfLE (leOfHom k)) ≫ eqToHom rfl
      simp)
    (hc := by
      intro i j k
      apply Under.UnderMorphism.ext
      simp only [Under.comp_right, Under.eqToHom_right]
      have hi := hblock i.1.1.1 i.1.1.2 i.2
      change eqToHom ha.symm ≫ σ.map (homOfLE j.1.1.2) =
        eqToHom hi.symm ≫ σ.map (homOfLE (leOfHom k)) ≫ eqToHom rfl
      rw [← hid i.1.1.1 i.1.1.2 i.2]
      simp only [eqToHom_refl, Category.comp_id, Category.assoc]
      rw [← Functor.map_comp]
      rfl)
  refine ⟨joinCut p hp L T, H, ?_⟩
  intro i
  have eH : (G.obj ((joinCut p hp L T).obj i)).right = σ.obj i.1.1 :=
    congrArg (fun U ↦ (U.obj i).right) H
  by_cases hi : p i
  · have e : (joinCut p hp L T).obj i = Join.left (L.obj ⟨i, hi⟩) := by
      change (Join.mapPair L T).obj (cutObj p i) = _
      rw [cutObj_left p i hi]
      rfl
    suffices ∀ (x : Join Star.{u} (F.EarlierFactorization β f)),
        x = Join.left (L.obj ⟨i, hi⟩) → ∀ ex : (G.obj x).right = σ.obj i.1.1,
          eqToHom ex.symm ≫ ((F.gapWithFirst β f).obj x).hom.right =
            σ.map (homOfLE i.2.le) ≫ eqToHom hb from this _ e eH
    intro x ex _
    subst x
    have hx := hblock i.1.1 i.1.2 hi
    change eqToHom hx ≫ F.stageEndo β f = σ.map (homOfLE i.2.le) ≫ eqToHom hb
    have hf' : F.stageEndo β f = vertexEndo σ (hac.trans hcb.le) ha hb := rfl
    have hm : eqToHom ha.symm ≫ σ.map (homOfLE (hac.trans hcb.le)) =
        eqToHom hx.symm ≫ σ.map (homOfLE i.2.le) := by
      rw [show σ.map (homOfLE (hac.trans hcb.le)) =
          σ.map (homOfLE i.1.2) ≫ σ.map (homOfLE i.2.le) from σ.map_comp _ _,
        ← Category.assoc, hid i.1.1 i.1.2 hi]
    rw [hf']
    unfold vertexEndo
    rw [← Category.assoc (eqToHom ha.symm), hm]
    simp
  · have e : (joinCut p hp L T).obj i = Join.right (T.obj ⟨i, hi⟩) := by
      change (Join.mapPair L T).obj (cutObj p i) = _
      rw [cutObj_right p i hi]
      rfl
    suffices ∀ (x : Join Star.{u} (F.EarlierFactorization β f)),
        x = Join.right (T.obj ⟨i, hi⟩) → ∀ ex : (G.obj x).right = σ.obj i.1.1,
          eqToHom ex.symm ≫ ((F.gapWithFirst β f).obj x).hom.right =
            σ.map (homOfLE i.2.le) ≫ eqToHom hb from this _ e eH
    intro x ex _
    subst x
    change eqToHom rfl ≫ (σ.map (homOfLE i.2.le) ≫ eqToHom hb) = _
    simp

end
end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join

namespace HigherToposTheory.ReedyCategory.GoodFiltration

open ReedyStage

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

section
variable {n : ℕ} (σ : ComposableArrows (F.Stage β) n)

structure AdjoinedBlock where
  first : Fin (n + 1)
  last : Fin (n + 1)
  le_last : first ≤ last
  star : ∀ i, first ≤ i → i ≤ last → σ.obj i = F.stageStar β
  identity : ∀ i (hi : first ≤ i) (hj : i ≤ last),
    eqToHom (star first le_rfl le_last).symm ≫ σ.map (homOfLE hi) = eqToHom (star i hi hj).symm

theorem AdjoinedBlock.first_star (B : F.AdjoinedBlock β σ) :
    σ.obj B.first = F.stageStar β := B.star _ le_rfl B.le_last

set_option backward.isDefEq.respectTransparency false in
noncomputable def wordTailLiftOfBlocks (m : ℕ)
    (B : Fin (m + 1) → F.AdjoinedBlock β σ) (f : Fin m → F.Endo β)
    (hl : ∀ j : Fin m, (B j.castSucc).last < (B j.succ).first)
    (hf : ∀ j : Fin m,
      vertexEndo σ ((B j.castSucc).le_last.trans (hl j).le)
        ((B j.castSucc).first_star) ((B j.succ).first_star) = F.stageEndo β (f j))
    (hg : ∀ (j : Fin m) i, (B j.castSucc).last < i → i < (B j.succ).first →
      σ.obj i ≠ F.stageStar β)
    (hx : ∀ i, (B (Fin.last m)).last < i → σ.obj i ≠ F.stageStar β) :
    {T : TailAt (B 0).first ⥤ F.wordTail β (List.ofFn f) //
      T ⋙ F.wordTailFunctor β (List.ofFn f) = F.anchorUnder β σ (B 0).first (B 0).first_star} := by
  induction m with
  | zero =>
    rw [List.ofFn_zero]
    exact F.wordTailLiftNil β σ (B 0).first (B 0).last (B 0).first_star
      (B 0).star (B 0).identity hx
  | succ m ih =>
    let A := B 0
    let N := B ((0 : Fin (m + 1)).succ)
    let fs := List.ofFn (fun j : Fin m ↦ f j.succ)
    have ht := ih (fun j ↦ B j.succ) (fun j ↦ f j.succ)
      (fun j ↦ hl j.succ) (fun j ↦ hf j.succ) (fun j ↦ hg j.succ) hx
    let L := F.wordHeadLift β σ A.first A.last N.first A.first_star N.first_star
      A.le_last (hl 0) A.star A.identity (hg 0) (f 0)
      (congrArg (fun k ↦ k.hom) (hf 0))
    rw [List.ofFn_succ]
    exact F.wordTailLiftCons β σ A.first N.first A.first_star N.first_star (f 0) fs
      (A.le_last.trans (hl 0).le) (hf 0) L.1 ht.1 L.2.choose ht.2 L.2.choose_spec

end

namespace StarPositions

variable {F β} {n m : ℕ} {σ : ComposableArrows (F.Stage β) n} (P : F.StarPositions β σ)
  (q : ⦋P.dim⦌ ⟶ ⦋m⦌) [Epi q] (τ : ComposableArrows (F.Stage β) m)
  (hτ : P.trace = (nerve (F.Stage β)).map q.op τ)

def adjoinedBlock (v : Fin (m + 1)) : F.AdjoinedBlock β σ where
  first := P.blockFirst q v
  last := P.blockLast q v
  le_last := P.blockFirst_le_last q v
  star _ := P.blockInterior_star q τ hτ v
  identity i hi hj := by
    have e := P.blockInterior_composite q τ hτ v (i := P.blockFirst q v) (j := i)
      le_rfl hi hj (P.blockInterior_star q τ hτ v le_rfl (P.blockFirst_le_last q v))
      (P.blockInterior_star q τ hτ v hi hj)
    unfold vertexEndo at e
    rw [← cancel_mono (eqToHom (P.blockInterior_star q τ hτ v hi hj)), Category.assoc, e,
      eqToHom_trans, eqToHom_refl]

set_option backward.isDefEq.respectTransparency false in
/-- Lift a simplex to the actual word determined by the reduced trace of its adjoined vertices. -/
noncomputable def wordLiftOfTrace :
    {s : ComposableArrows (F.WordSource β (P.wordOfTrace q τ hτ)) n //
      s ⋙ F.wordFunctor β (P.wordOfTrace q τ hτ) = σ} := by
  let B := P.adjoinedBlock q τ hτ
  let a := (B 0).first
  let ha := (B 0).first_star
  let f (j : Fin m) := (vertexEndo τ (Fin.castSucc_le_succ j)
    (P.reduced_obj_star q τ hτ j.castSucc) (P.reduced_obj_star q τ hτ j.succ)).hom
  have hl (j : Fin m) : (B j.castSucc).last < (B j.succ).first := P.gapStart_lt_gapEnd q j
  have hf (j : Fin m) :
      vertexEndo σ ((B j.castSucc).le_last.trans (hl j).le)
        ((B j.castSucc).first_star) ((B j.succ).first_star) = F.stageEndo β (f j) := by
    apply ObjectProperty.hom_ext
    have he := P.gapEndo_eq_traceLetter q τ hτ j
    change _ = (List.ofFn f)[j.val]'(by simp) at he
    rw [List.getElem_ofFn] at he
    rw [← he]
    let A := B j.castSucc
    change (vertexEndo σ (A.le_last.trans (hl j).le) A.first_star (B j.succ).first_star).hom =
      (vertexEndo σ (hl j).le (A.star _ A.le_last le_rfl) (B j.succ).first_star).hom
    congr 1
    unfold vertexEndo
    rw [show σ.map (homOfLE (A.le_last.trans (hl j).le)) =
        σ.map (homOfLE A.le_last) ≫ σ.map (homOfLE (hl j).le) from σ.map_comp _ _]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom A.first_star.symm) (σ.map (homOfLE A.le_last)), A.identity _ A.le_last le_rfl]
  let T := F.wordTailLiftOfBlocks β σ m B f hl hf
    (fun j _ hi hj ↦ P.gapInterior_ne_star q j hi hj) (fun _ hi ↦ P.afterLast_ne_star q hi)
  let Q : {i : Fin (n + 1) // ¬ i < a} ⥤ TailAt a :=
    { obj i := ⟨i.1, le_of_not_gt i.2⟩
      map k := homOfLE (leOfHom k) }
  apply F.wordLiftOfTail β σ (List.ofFn f) a ha (fun _ hi ↦ P.beforeFirst_ne_star q hi) (Q ⋙ T.1)
  exact congrArg (fun U ↦ Q ⋙ U) T.2

end StarPositions

/-- Every simplex in the open successor stratum has a preimage in an actual word cell. -/
theorem wordCellMap_surjective_on_successor {n k : ℕ} (σ : (nerve (F.Stage β)) _⦋k⦌)
    (h : σ ∈ (F.stringStage β (n + 1)).obj (op ⦋k⦌))
    (hn : σ ∉ (F.stringStage β n).obj (op ⦋k⦌)) :
    ∃ (fs : F.SuccessorWords β n) (z : (F.wordCell β fs.1) _⦋k⦌),
      (F.wordCellMap β fs.1).app (op ⦋k⦌) z = σ := by
  obtain ⟨P, q, hq, τ, hτ⟩ := F.exists_starTrace_of_mem_succ β h hn
  let fs : F.SuccessorWords β n :=
    ⟨P.wordOfTrace q τ.1 hτ, P.wordOfTrace_length q τ.1 hτ, P.wordOfTrace_ne_id q τ.1 hτ τ.2⟩
  let s := P.wordLiftOfTrace q τ.1 hτ
  let z := (F.wordCellIso β fs.1).inv.app (op ⦋k⦌) s.1
  refine ⟨fs, z, ?_⟩
  change (F.wordNerveMap β fs.1).app (op ⦋k⦌)
    ((F.wordCellIso β fs.1).hom.app (op ⦋k⦌) z) = σ
  have e : (F.wordCellIso β fs.1).hom.app (op ⦋k⦌) z = s.1 := by
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.wordCellIso β fs.1).inv_hom_id (op ⦋k⦌)) s.1
  rw [e]
  exact s.2

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Join

namespace HigherToposTheory.ReedyCategory.GoodFiltration

open ReedyStage

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

private theorem join_edge_eq {A B : Type u} [SmallCategory A] [SmallCategory B]
    {x : A} {y : B} (k : Join.left x ⟶ Join.right y) : k = Join.edge x y :=
  Subsingleton.elim (α := PUnit) _ _

private theorem stage_eqToHom_hom {x y : F.Stage β} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) :=
  eqToHom_map (F.atStage β).ι h

abbrev tailStage (fs : List (F.Endo β)) :=
  F.wordTailFunctor β fs ⋙ Under.forget (F.stageStar β)

set_option backward.isDefEq.respectTransparency false in
private instance tailStage_faithful (fs : List (F.Endo β)) : (F.tailStage β fs).Faithful := by
  induction fs with
  | nil =>
    refine ⟨?_⟩
    rintro (x | x) (y | y) k l e
    · exact Subsingleton.elim (α := ULift (x ⟶ y)) _ _
    · exact Subsingleton.elim (α := PUnit) _ _
    · exact (Join.false_of_right_to_left k).elim
    · exact congrArg ULift.up ((F.outgoingStage β).map_injective e : k.down = l.down)
  | cons f fs ih =>
    refine ⟨?_⟩
    rintro ((x | x) | x) ((y | y) | y) k l e
    · exact Subsingleton.elim (α := ULift (ULift (x ⟶ y))) _ _
    · exact Subsingleton.elim (α := ULift PUnit) _ _
    · exact Subsingleton.elim (α := PUnit) _ _
    · exact (Join.false_of_right_to_left k.down).elim
    · exact congrArg (fun t ↦ ULift.up (ULift.up t))
        (EarlierFactorization.hom_ext (congrArg (fun a ↦ a.hom) e) :
          k.down.down = l.down.down)
    · exact Subsingleton.elim (α := PUnit) _ _
    · exact (Join.false_of_right_to_left k).elim
    · exact (Join.false_of_right_to_left k).elim
    · exact congrArg ULift.up ((F.tailStage β fs).map_injective e : k.down = l.down)

set_option backward.isDefEq.respectTransparency false in
instance wordFunctor_faithful (fs : List (F.Endo β)) : (F.wordFunctor β fs).Faithful where
  map_injective {x y} k l e := by
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg ULift.up ((F.incomingStage β).map_injective e : k.down = l.down)
    · exact Subsingleton.elim _ _
    · exact (Join.false_of_right_to_left k).elim
    · exact congrArg ULift.up ((F.tailStage β fs).map_injective e : k.down = l.down)

private theorem over_mk_eq' {C : Type*} [Category* C] {a b s : C}
    (h : a = b) {f : a ⟶ s} {g : b ⟶ s} (e : f = eqToHom h ≫ g) :
    Over.mk f = Over.mk g := by
  subst b
  simpa using congrArg Over.mk e

private theorem under_mk_eq' {a b s : J} (h : a = b) {f : s ⟶ a} {g : s ⟶ b}
    (e : f = g ≫ eqToHom h.symm) : Under.mk f = Under.mk g := by
  subst b
  simpa using congrArg Under.mk e

private theorem factorization_eq {f : F.Endo β} {a b : F.EarlierFactorization β f}
    (h : a.mid = b.mid) (hl : a.leftLeg = b.leftLeg ≫ eqToHom h.symm)
    (hr : a.rightLeg = eqToHom h ≫ b.rightLeg) : a = b := by
  apply ObjectProperty.FullSubcategory.ext
  let hu : a.obj.left = b.obj.left := under_mk_eq' h hl
  apply over_mk_eq' hu
  apply Under.UnderMorphism.ext
  change a.rightLeg = (eqToHom hu).right ≫ b.rightLeg
  rw [Under.eqToHom_right]
  exact hr

/-- Two vertices record the same maps on the same side of an adjoined copy. -/
def legsAgree {A : Type u} [SmallCategory A] (G : A ⥤ F.Stage β)
    (c : A) {x y : A} (h : G.obj x = G.obj y) : Prop :=
  (∃ (k : c ⟶ x) (l : c ⟶ y), G.map k = G.map l ≫ eqToHom h.symm) ∨
    (∃ (k : x ⟶ c) (l : y ⟶ c), G.map k = eqToHom h ≫ G.map l)

private theorem tail_to_first_star (fs : List (F.Endo β)) {x : F.wordTail β fs}
    (k : x ⟶ F.wordTailStar β fs 0) : (F.tailStage β fs).obj x = F.stageStar β := by
  cases fs with
  | nil =>
    rcases x with x | x
    · rfl
    · exact (Join.false_of_right_to_left k).elim
  | cons f fs =>
    rcases x with (x | x) | x
    · rfl
    · exact (Join.false_of_right_to_left k.down).elim
    · exact (Join.false_of_right_to_left k).elim

set_option backward.isDefEq.respectTransparency false in
private theorem tail_chart_injective {fs : List (F.Endo β)} {x y : F.wordTail β fs}
    (h : (F.tailStage β fs).obj x = (F.tailStage β fs).obj y)
    (hx : (F.tailStage β fs).obj x ≠ F.stageStar β)
    (hy : (F.tailStage β fs).obj y ≠ F.stageStar β)
    (H : ∀ j, F.legsAgree β (F.tailStage β fs) (F.wordTailStar β fs j) h) : x = y := by
  induction fs with
  | nil =>
    rcases x with x | x
    · exact (hx rfl).elim
    rcases y with y | y
    · exact (hy rfl).elim
    rcases H 0 with ⟨k, l, e⟩ | ⟨k, _, _⟩
    · have hk : k = Join.edge _ _ := join_edge_eq _
      have hl : l = Join.edge _ _ := join_edge_eq _
      subst k
      subst l
      congr 1
      apply ObjectProperty.FullSubcategory.ext
      apply under_mk_eq' (congrArg ObjectProperty.FullSubcategory.obj h)
      have ek := congrArg (fun z ↦ z.hom) e
      change x.obj.hom = y.obj.hom ≫ (eqToHom h.symm).hom at ek
      rw [F.stage_eqToHom_hom β] at ek
      exact ek
    · exact (Join.false_of_right_to_left k).elim
  | cons f fs ih =>
    rcases x with (x | x) | x
    · exact (hx rfl).elim
    · rcases y with (y | y) | y
      · exact (hy rfl).elim
      · congr 2
        apply F.factorization_eq β (congrArg ObjectProperty.FullSubcategory.obj h)
        · rcases H 0 with ⟨k, l, e⟩ | ⟨k, _, _⟩
          · have hk : k.down = Join.edge _ _ := join_edge_eq _
            have hl : l.down = Join.edge _ _ := join_edge_eq _
            have ek := congrArg (fun z ↦ z.hom) e
            change ((F.gapWithFirst β f).map k.down).left.right.hom =
              ((F.gapWithFirst β f).map l.down).left.right.hom ≫ (eqToHom h.symm).hom at ek
            rw [hk, hl] at ek
            change x.leftLeg = y.leftLeg ≫ (eqToHom h.symm).hom at ek
            rw [F.stage_eqToHom_hom β] at ek
            exact ek
          · exact (Join.false_of_right_to_left k.down).elim
        · rcases H ((0 : Fin (fs.length + 1)).succ) with ⟨k, _, _⟩ | ⟨k, l, e⟩
          · exact (Join.false_of_right_to_left k).elim
          · have hk : k = Join.edge _ _ := join_edge_eq _
            have hl : l = Join.edge _ _ := join_edge_eq _
            subst k
            subst l
            have ek := congrArg (fun z ↦ z.hom) e
            cases fs <;>
              change x.rightLeg ≫ 𝟙 _ = (eqToHom h).hom ≫ (y.rightLeg ≫ 𝟙 _) at ek <;>
              simpa only [Category.comp_id, F.stage_eqToHom_hom β] using ek
      · rcases H ((0 : Fin (fs.length + 1)).succ) with ⟨k, _, _⟩ | ⟨_, l, _⟩
        · exact (Join.false_of_right_to_left k).elim
        · exact (hy (F.tail_to_first_star β fs l.down)).elim
    · rcases y with (y | y) | y
      · exact (hy rfl).elim
      · rcases H ((0 : Fin (fs.length + 1)).succ) with ⟨_, l, _⟩ | ⟨k, _, _⟩
        · exact (Join.false_of_right_to_left l).elim
        · exact (hx (F.tail_to_first_star β fs k.down)).elim
      · congr 1
        apply ih h hx hy
        intro j
        rcases H j.succ with ⟨k, l, e⟩ | ⟨k, l, e⟩
        · exact Or.inl ⟨k.down, l.down, e⟩
        · exact Or.inr ⟨k.down, l.down, e⟩

set_option backward.isDefEq.respectTransparency false in
theorem word_chart_injective {fs : List (F.Endo β)} {x y : F.WordSource β fs}
    (h : (F.wordFunctor β fs).obj x = (F.wordFunctor β fs).obj y)
    (hx : (F.wordFunctor β fs).obj x ≠ F.stageStar β)
    (hy : (F.wordFunctor β fs).obj y ≠ F.stageStar β)
    (H : ∀ j, F.legsAgree β (F.wordFunctor β fs) (F.wordStar β fs j) h) : x = y := by
  rcases x with x | x <;> rcases y with y | y
  · rcases H 0 with ⟨k, _, _⟩ | ⟨k, l, e⟩
    · exact (Join.false_of_right_to_left k).elim
    · have hk : k = Join.edge _ _ := join_edge_eq _
      have hl : l = Join.edge _ _ := join_edge_eq _
      subst k
      subst l
      congr 1
      apply ObjectProperty.FullSubcategory.ext
      apply over_mk_eq' (congrArg ObjectProperty.FullSubcategory.obj h)
      have ek := congrArg (fun z ↦ z.hom) e
      cases fs <;>
        change x.obj.hom ≫ 𝟙 _ = (eqToHom h).hom ≫ (y.obj.hom ≫ 𝟙 _) at ek <;>
        simpa only [Category.comp_id, F.stage_eqToHom_hom β] using ek
  · rcases H 0 with ⟨k, _, _⟩ | ⟨_, l, _⟩
    · exact (Join.false_of_right_to_left k).elim
    · exact (hy (F.tail_to_first_star β fs l.down)).elim
  · rcases H 0 with ⟨_, l, _⟩ | ⟨k, _, _⟩
    · exact (Join.false_of_right_to_left l).elim
    · exact (hx (F.tail_to_first_star β fs k.down)).elim
  · congr 1
    apply F.tail_chart_injective β h hx hy
    intro j
    rcases H j with ⟨k, l, e⟩ | ⟨k, l, e⟩
    · exact Or.inl ⟨k.down, l.down, e⟩
    · exact Or.inr ⟨k.down, l.down, e⟩

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join

namespace HigherToposTheory.ReedyCategory.GoodFiltration

open ReedyStage

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

private theorem trace_copy_positions {n : ℕ} {fs : List (F.Endo β)}
    (hfs : ∀ f ∈ fs, f ≠ 𝟙 _)
    (s t : ComposableArrows (F.WordSource β fs) n)
    (hs : ∀ v, ∃ i, s.obj i = F.wordStar β fs v)
    (ht : ∀ v, ∃ i, t.obj i = F.wordStar β fs v)
    (e : s ⋙ F.wordFunctor β fs = t ⋙ F.wordFunctor β fs)
    (c : Fin (n + 1)) (hc : (s ⋙ F.wordFunctor β fs).obj c = F.stageStar β) :
    s.obj c = t.obj c := by
  let trace : ∀ (s : ComposableArrows (F.WordSource β fs) n)
      (σ : ComposableArrows (F.Stage β) n) (P : F.StarPositions β σ),
      s ⋙ F.wordFunctor β fs = σ → (∀ v, ∃ i, s.obj i = F.wordStar β fs v) →
      ∃ q : ⦋P.dim⦌ ⟶ ⦋fs.length⦌, Epi q ∧
        P.trace = (nerve (F.Stage β)).map q.op (F.wordStarChain β fs ⋙ F.wordFunctor β fs) ∧
        ∀ i, F.wordStar β fs (q.toOrderHom i) = s.obj (P.positions i) := by
    intro u σ P he hu
    subst σ
    exact F.wordStarChain_trace_positions β u hu P
  let P := F.starPositions β (s ⋙ F.wordFunctor β fs) ⟨c, hc⟩
  obtain ⟨q, hq, eq, wq⟩ := trace s _ P rfl hs
  obtain ⟨r, hr, er, wr⟩ := trace t _ P e.symm ht
  let y : (nerve (F.Stage β)).nonDegenerate fs.length :=
    ⟨_, F.wordStarChain_nondegenerate β fs hfs⟩
  have he := (nerve (F.Stage β)).unique_nonDegenerate_map P.trace q y eq r y er
  subst r
  obtain ⟨i, hi⟩ := (P.mem_range c).2 hc
  exact (congrArg s.obj hi).symm.trans ((wq i).symm.trans ((wr i).trans (congrArg t.obj hi)))

set_option backward.isDefEq.respectTransparency false in
/-- The original word functor is injective on chains visiting every distinguished copy. -/
theorem wordChain_injective_on_complement {n : ℕ} {fs : List (F.Endo β)}
    (hfs : ∀ f ∈ fs, f ≠ 𝟙 _)
    (s t : ComposableArrows (F.WordSource β fs) n)
    (hs : ∀ v, ∃ i, s.obj i = F.wordStar β fs v)
    (ht : ∀ v, ∃ i, t.obj i = F.wordStar β fs v)
    (e : s ⋙ F.wordFunctor β fs = t ⋙ F.wordFunctor β fs) : s = t := by
  let G := F.wordFunctor β fs
  have h (i : Fin (n + 1)) : G.obj (s.obj i) = G.obj (t.obj i) :=
    congrArg (fun U ↦ U.obj i) e
  have starEq (i : Fin (n + 1)) (hi : G.obj (s.obj i) = F.stageStar β) : s.obj i = t.obj i :=
    F.trace_copy_positions β hfs s t hs ht e i hi
  apply chain_eq_of_comp_eq G _ e
  intro i
  by_cases hi : G.obj (s.obj i) = F.stageStar β
  · exact starEq i hi
  apply F.word_chart_injective β (h i) hi (fun hj ↦ hi ((h i).trans hj))
  intro j
  obtain ⟨c, hc⟩ := hs j
  have ec := starEq c ((congrArg G.obj hc).trans (F.wordStar_image β fs j))
  have hd : t.obj c = F.wordStar β fs j := ec.symm.trans hc
  rcases le_total c i with hci | hic
  · refine Or.inl ⟨eqToHom hc.symm ≫ s.map (homOfLE hci),
      eqToHom hd.symm ≫ t.map (homOfLE hci), ?_⟩
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    rw [chain_map_eq_of_comp_eq G e (homOfLE hci)]
    simp [G]
  · refine Or.inr ⟨s.map (homOfLE hic) ≫ eqToHom hc, t.map (homOfLE hic) ≫ eqToHom hd, ?_⟩
    simp only [Functor.map_comp, eqToHom_map]
    rw [chain_map_eq_of_comp_eq G e (homOfLE hic)]
    simp [G]

/-- In the successor coproduct, a simplex outside the previous stage has at most one lift. -/
theorem wordCellMap_injective_on_successor {n k : ℕ} {fs gs : F.SuccessorWords β n}
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _)
    (z : (F.wordCell β fs.1) _⦋k⦌) (w : (F.wordCell β gs.1) _⦋k⦌)
    (e : (F.wordCellMap β fs.1).app (op ⦋k⦌) z =
      (F.wordCellMap β gs.1).app (op ⦋k⦌) w)
    (h : (F.wordCellMap β fs.1).app (op ⦋k⦌) z ∉ (F.stringStage β n).obj (op ⦋k⦌)) :
    (⟨fs, z⟩ : Σ fs : F.SuccessorWords β n, (F.wordCell β fs.1) _⦋k⦌) = ⟨gs, w⟩ := by
  classical
  let s := (F.wordCellIso β fs.1).hom.app (op ⦋k⦌) z
  let t := (F.wordCellIso β gs.1).hom.app (op ⦋k⦌) w
  change s ⋙ F.wordFunctor β fs.1 = t ⋙ F.wordFunctor β gs.1 at e
  have hz : ∀ v, ∃ i, s.obj i = F.wordStar β fs.1 v := by
    by_contra! hn
    exact h ((F.wordCellMap_mem_previous_iff β fs.2.2 fs.2.1 hId z).2 hn)
  have hw : ∀ v, ∃ i, t.obj i = F.wordStar β gs.1 v := by
    by_contra! hn
    apply h
    change s ⋙ F.wordFunctor β fs.1 ∈ _
    rw [e]
    exact (F.wordCellMap_mem_previous_iff β gs.2.2 gs.2.1 hId w).2 hn
  have ef : fs = gs := Subtype.ext (F.word_eq_of_same_image β fs.2.2 gs.2.2 s t hz hw e)
  subst gs
  have est := F.wordChain_injective_on_complement β fs.2.2 s t hz hw e
  exact congrArg (Sigma.mk fs)
    (((mono_iff_injective ((F.wordCellIso β fs.1).hom.app (op ⦋k⦌))).1 inferInstance) est)

/-- Degreewise equivalence between the complement of the word boundaries and the open
successor stratum. Its forward map is evaluation of the actual successor cell leg. -/
noncomputable def successorComplementEquiv (n k : ℕ)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    {z : Σ fs : F.SuccessorWords β n, (F.wordCell β fs.1) _⦋k⦌ //
        z.2 ∉ Set.range ((F.wordBoundaryMap β z.1.1).app (op ⦋k⦌))} ≃
      {z : (F.stringStage β (n + 1)).toSSet _⦋k⦌ //
        z.1 ∉ (F.stringStage β n).obj (op ⦋k⦌)} := by
  let d := op ⦋k⦌
  have he (fs : F.SuccessorWords β n) (z : (F.wordCell β fs.1) _⦋k⦌) :
      z ∈ Set.range ((F.wordBoundaryMap β fs.1).app d) ↔
        (F.wordCellMap β fs.1).app d z ∈ (F.stringStage β n).obj d := by
    change z ∈ (SSet.Subcomplex.range _).obj d ↔
      z ∈ (SSet.Subcomplex.preimage (F.stringStage β n) (F.wordCellMap β fs.1)).obj d
    rw [F.wordBoundary_preimage β fs.2.2 fs.2.1 hId]
  refine Equiv.ofBijective (fun z ↦
    ⟨(F.successorCellLeg β z.1.1 hId).app d z.1.2, fun h ↦ z.2 ((he _ _).2 h)⟩) ⟨?_, ?_⟩
  · intro x y e
    apply Subtype.ext
    exact F.wordCellMap_injective_on_successor β hId x.1.2 y.1.2
      (congrArg (fun w ↦ w.1.1) e) (fun h ↦ x.2 ((he _ _).2 h))
  · intro x
    obtain ⟨fs, z, hz⟩ := F.wordCellMap_surjective_on_successor β x.1.1 x.1.2 x.2
    exact ⟨⟨⟨fs, z⟩, fun h ↦ x.2 (hz ▸ (he fs z).1 h)⟩, Subtype.ext (Subtype.ext hz)⟩

end HigherToposTheory.ReedyCategory.GoodFiltration

end
