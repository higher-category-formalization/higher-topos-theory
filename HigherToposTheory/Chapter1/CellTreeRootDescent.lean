module

public import HigherToposTheory.Chapter1.CellTreeBaseChange
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import HigherToposTheory.Chapter1.CellTreeSingleVertexExtension
import HigherToposTheory.Chapter1.LowerCellSubtrees
import HigherToposTheory.Chapter1.LowerStageDiagramAssembly
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# Compact-root descent for small cell trees (HTT Lemma A.1.5.11)

Formalizes [HTT Lemma A.1.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=824)
(April 9, 2017, printed pp. 806–807):

Given a cocomplete `κ`-accessible category `C` (in particular, any `κ`-locally presentable
category), a `κ`-small `S`-tree `T : CellTree S X A` whose generating cell sources are
`κ`-compact (`IsCardinalPresentable (T.cellSource a) κ`), there exist a `κ`-compact object
`X' : C`, a morphism `f : X' ⟶ X`, a `CellTree S X' A` (`T'`) with the exact same generating
cells, and an isomorphism of `S`-trees `(T'.baseChange f) ≅ T` under `X` (compatible with
attaching maps and cell maps at every vertex).

In particular, the induced colimit inclusion `X ⟶ Y_A` of `T` is a pushout of `X' ⟶ Y'_A`
along `f : X' ⟶ X` (`RootDescent.totalIsPushout`), supplying the exact descent step needed
for HTT Proposition `A.1.5.12` and Corollary `A.1.5.13`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe w v u

namespace HigherToposTheory.CellTree

/-! ### Section 1: Public structure for compact-root descent -/

/-- The output of **HTT Lemma A.1.5.11**: a `κ`-compact root `root`, a map `rootMap : root ⟶ X`,
an `S`-tree `tree` over `root` sharing the exact generating cells of `T`, and an isomorphism of
`S`-trees `tree.baseChange rootMap ≅ T` under `X` (a natural isomorphism on diagrams compatible
with every attaching map and cell map). -/
structure RootDescent {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
    {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C} {X : C}
    (T : CellTree S X A) (κ : Cardinal.{w}) [Fact κ.IsRegular] where
  root : C
  presentable : IsCardinalPresentable root κ
  rootMap : root ⟶ X
  tree : CellTree S root A
  cellSource_eq (a : A) : tree.cellSource a = T.cellSource a
  cellTarget_eq (a : A) : tree.cellTarget a = T.cellTarget a
  cell_eq (a : A) :
    tree.cell a ≫ eqToHom (cellTarget_eq a) = eqToHom (cellSource_eq a) ≫ T.cell a
  diagramIso : (tree.baseChange rootMap).diagram ≅ T.diagram
  attach_eq (a : A) :
    (tree.baseChange rootMap).attach a ≫
        (HasColimit.isoOfNatIso (Functor.isoWhiskerLeft
          (show Monotone ((↑) : Set.Iio a → A) from fun _ _ h ↦ h).functor diagramIso)).hom.right =
      eqToHom (cellSource_eq a) ≫ T.attach a
  cellMap_eq (a : A) :
    (tree.baseChange rootMap).cellMap a ≫ (diagramIso.hom.app a).right =
      eqToHom (cellTarget_eq a) ≫ T.cellMap a

namespace RootDescent

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
  {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C} {X : C}
  {T : CellTree S X A} {κ : Cardinal.{w}} [Fact κ.IsRegular] (D : T.RootDescent κ)

/-- For any subset `B : Set A`, the pushout of `colimit (restrict D.tree.diagram B)` along
`D.rootMap` is canonically isomorphic under `X` to `colimit (restrict T.diagram B)`. -/
@[expose]
noncomputable def colimitIso (B : Set A) :
    (Under.pushout D.rootMap).obj (colimit (restrict D.tree.diagram B)) ≅
      colimit (restrict T.diagram B) :=
  D.tree.baseChangeColimitIso D.rootMap B ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerLeft
      (show Monotone ((↑) : B → A) from fun _ _ h ↦ h).functor D.diagramIso)

set_option backward.isDefEq.respectTransparency false in
/-- For any subset `B : Set A`, the root leg of `colimit (restrict T.diagram B)` is a pushout
of the root leg of `colimit (restrict D.tree.diagram B)` along `D.rootMap`. -/
theorem colimitIsPushout (B : Set A) :
    IsPushout (colimit (restrict D.tree.diagram B)).hom D.rootMap
      (pushout.inl (colimit (restrict D.tree.diagram B)).hom D.rootMap ≫
        (D.colimitIso B).hom.right)
      (colimit (restrict T.diagram B)).hom := by
  let e := (Under.forget X).mapIso (D.colimitIso B)
  refine (IsPushout.of_hasPushout (colimit (restrict D.tree.diagram B)).hom D.rootMap).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    (by simp) (by simp) (by simp [e]) ?_
  dsimp only [e, Iso.refl_hom, Under.forget_map]
  rw [Category.id_comp]
  exact Under.w (D.colimitIso B).hom

/-- The total colimit inclusion `X ⟶ Y_A` of `T` is a pushout of `D.root ⟶ Y'_A` along
`D.rootMap : D.root ⟶ X`. -/
theorem totalIsPushout :
    IsPushout (colimit (restrict D.tree.diagram Set.univ)).hom D.rootMap
      (pushout.inl (colimit (restrict D.tree.diagram Set.univ)).hom D.rootMap ≫
        (D.colimitIso Set.univ).hom.right)
      (colimit (restrict T.diagram Set.univ)).hom :=
  D.colimitIsPushout Set.univ

end RootDescent

/-! ### Section 2: Coherence helpers for `Under.pushout` -/

section PushoutCoherence

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [HasPushouts C]

private theorem under_pushout_hom_ext {X Y : C} {f : X ⟶ Y} {P : Under X} {Q : Under Y}
    {u v : (Under.pushout f).obj P ⟶ Q}
    (h : pushout.inl P.hom f ≫ u.right = pushout.inl P.hom f ≫ v.right) : u = v := by
  ext
  apply pushout.hom_ext h
  exact (Under.w u).trans (Under.w v).symm

private theorem inl_pushout_map_right {X Y : C} (f : X ⟶ Y) {P Q : Under X} (u : P ⟶ Q) :
    pushout.inl P.hom f ≫ ((Under.pushout f).map u).right = u.right ≫ pushout.inl Q.hom f :=
  pushout.inl_desc _ _ _

/-- Direct pushout identity isomorphism `Under.pushout (𝟙 X) ≅ 𝟭 (Under X)` with explicit `pushout.inl`. -/
private noncomputable def pushoutIdIso {X : C} : Under.pushout (𝟙 X) ≅ 𝟭 (Under X) :=
  NatIso.ofComponents
    (fun P ↦
      let e : pushout P.hom (𝟙 X) ≅ P.right :=
        { hom := pushout.desc (𝟙 P.right) P.hom (by simp)
          inv := pushout.inl P.hom (𝟙 X)
          hom_inv_id := by
            apply pushout.hom_ext
            · rw [pushout.inl_desc_assoc, Category.id_comp, Category.comp_id]
            · rw [pushout.inr_desc_assoc, pushout.condition, Category.id_comp, Category.comp_id]
          inv_hom_id := pushout.inl_desc _ _ _ }
      Under.isoMk e (pushout.inr_desc _ _ _))
    (fun {P Q} u ↦ by
      apply under_pushout_hom_ext
      change pushout.inl P.hom (𝟙 X) ≫ ((Under.pushout (𝟙 X)).map u).right ≫
          pushout.desc (𝟙 Q.right) Q.hom _ =
        pushout.inl P.hom (𝟙 X) ≫ pushout.desc (𝟙 P.right) P.hom _ ≫ u.right
      rw [← Category.assoc, inl_pushout_map_right, Category.assoc, pushout.inl_desc,
        Category.comp_id, ← Category.assoc, pushout.inl_desc, Category.id_comp])

private theorem inl_pushoutIdIso_hom_right {X : C} (P : Under X) :
    pushout.inl P.hom (𝟙 X) ≫ (pushoutIdIso.hom.app P).right = 𝟙 P.right :=
  pushout.inl_desc _ _ _

/-- Direct pushout composition iso `Under.pushout fg ≅ Under.pushout f ⋙ Under.pushout g` along
`h : f ≫ g = fg`, with explicit `pushout.inl` formulas. -/
private noncomputable def pushoutEqComp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (h : f ≫ g = fg) :
    Under.pushout fg ≅ Under.pushout f ⋙ Under.pushout g :=
  NatIso.ofComponents
    (fun P ↦
      let e : pushout P.hom fg ≅ pushout (pushout.inr P.hom f) g :=
        { hom := pushout.desc (pushout.inl P.hom f ≫ pushout.inl (pushout.inr P.hom f) g)
            (pushout.inr (pushout.inr P.hom f) g)
            (by rw [← Category.assoc, pushout.condition, Category.assoc, pushout.condition,
                ← Category.assoc, h])
          inv := pushout.desc
            (pushout.desc (pushout.inl P.hom fg) (g ≫ pushout.inr P.hom fg)
              (by rw [← Category.assoc, h, pushout.condition]))
            (pushout.inr P.hom fg)
            (pushout.inr_desc _ _ _)
          hom_inv_id := by
            apply pushout.hom_ext
            · rw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, pushout.inl_desc,
                Category.comp_id]
            · rw [pushout.inr_desc_assoc, pushout.inr_desc, Category.comp_id]
          inv_hom_id := by
            apply pushout.hom_ext
            · rw [pushout.inl_desc_assoc, Category.comp_id]
              apply pushout.hom_ext
              · rw [pushout.inl_desc_assoc, pushout.inl_desc]
              · rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, ← pushout.condition]
            · rw [pushout.inr_desc_assoc, pushout.inr_desc, Category.comp_id] }
      Under.isoMk e (pushout.inr_desc _ _ _))
    (fun {P Q} u ↦ by
      apply under_pushout_hom_ext
      change pushout.inl P.hom fg ≫ ((Under.pushout fg).map u).right ≫
          pushout.desc (pushout.inl Q.hom f ≫ pushout.inl (pushout.inr Q.hom f) g) _ _ =
        pushout.inl P.hom fg ≫
          pushout.desc (pushout.inl P.hom f ≫ pushout.inl (pushout.inr P.hom f) g) _ _ ≫
          ((Under.pushout g).map ((Under.pushout f).map u)).right
      rw [← Category.assoc, inl_pushout_map_right, Category.assoc, pushout.inl_desc,
        pushout.inl_desc_assoc]
      change u.right ≫ pushout.inl Q.hom f ≫ pushout.inl ((Under.pushout f).obj Q).hom g =
        (pushout.inl P.hom f ≫ pushout.inl ((Under.pushout f).obj P).hom g) ≫
          ((Under.pushout g).map ((Under.pushout f).map u)).right
      rw [Category.assoc, inl_pushout_map_right, ← Category.assoc (pushout.inl P.hom f),
        inl_pushout_map_right, Category.assoc])

private theorem inl_pushoutEqComp_hom_right {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (h : f ≫ g = fg) (P : Under X) :
    pushout.inl P.hom fg ≫ ((pushoutEqComp h).hom.app P).right =
      pushout.inl P.hom f ≫ pushout.inl ((Under.pushout f).obj P).hom g :=
  pushout.inl_desc _ _ _

@[reassoc]
private theorem inl_pushoutEqComp_inv_right {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (h : f ≫ g = fg) (P : Under X) :
    pushout.inl P.hom f ≫ pushout.inl ((Under.pushout f).obj P).hom g ≫
        ((pushoutEqComp h).inv.app P).right =
      pushout.inl P.hom fg := by
  change pushout.inl P.hom f ≫ pushout.inl (pushout.inr P.hom f) g ≫
    pushout.desc (pushout.desc (pushout.inl P.hom fg) (g ≫ pushout.inr P.hom fg) _)
      (pushout.inr P.hom fg) _ = pushout.inl P.hom fg
  rw [pushout.inl_desc, pushout.inl_desc]

private theorem pushoutEqComp_assoc {W X Y Z : C} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    {fg : W ⟶ Y} {gh : X ⟶ Z} {fgh : W ⟶ Z}
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh₁ : fg ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh)
    (P : Under W) :
    (pushoutEqComp hfgh₁).hom.app P ≫ (Under.pushout h).map ((pushoutEqComp hfg).hom.app P) =
      (pushoutEqComp hfgh₂).hom.app P ≫ (pushoutEqComp hgh).hom.app ((Under.pushout f).obj P) := by
  apply under_pushout_hom_ext
  have h1 : pushout.inl P.hom fgh ≫
      (((pushoutEqComp hfgh₁).hom.app P ≫ (Under.pushout h).map ((pushoutEqComp hfg).hom.app P)).right) =
      pushout.inl P.hom f ≫ pushout.inl ((Under.pushout f).obj P).hom g ≫
        pushout.inl ((Under.pushout g).obj ((Under.pushout f).obj P)).hom h := by
    change pushout.inl P.hom fgh ≫ ((pushoutEqComp hfgh₁).hom.app P).right ≫
        ((Under.pushout h).map ((pushoutEqComp hfg).hom.app P)).right = _
    rw [← Category.assoc, inl_pushoutEqComp_hom_right, Category.assoc, inl_pushout_map_right,
      ← Category.assoc, inl_pushoutEqComp_hom_right, Category.assoc]
    rfl
  have h2 : pushout.inl P.hom fgh ≫
      (((pushoutEqComp hfgh₂).hom.app P ≫ (pushoutEqComp hgh).hom.app ((Under.pushout f).obj P)).right) =
      pushout.inl P.hom f ≫ pushout.inl ((Under.pushout f).obj P).hom g ≫
        pushout.inl ((Under.pushout g).obj ((Under.pushout f).obj P)).hom h := by
    change pushout.inl P.hom fgh ≫ ((pushoutEqComp hfgh₂).hom.app P).right ≫
        ((pushoutEqComp hgh).hom.app ((Under.pushout f).obj P)).right = _
    rw [← Category.assoc, inl_pushoutEqComp_hom_right, Category.assoc, inl_pushoutEqComp_hom_right]
  exact h1.trans h2.symm

end PushoutCoherence

/-! ### Section 3: `κ`-filtered pushout tail colimit factorization -/

section PushoutTail

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
  {I : Type w} [PartialOrder I] (F : I ⥤ C) (c : Cocone F)

private noncomputable def pushoutTailDiagram {i₀ : I} (P : Under (F.obj i₀)) :
    Under i₀ ⥤ C where
  obj u := pushout P.hom (F.map u.hom)
  map {u v} g := pushout.desc (pushout.inl P.hom (F.map v.hom))
    (F.map g.right ≫ pushout.inr P.hom (F.map v.hom)) (by
      rw [← Category.assoc, ← F.map_comp, Under.w g, pushout.condition])
  map_id u := by
    apply pushout.hom_ext
    · simp
    · simp
  map_comp {u v w} g h := by
    apply pushout.hom_ext
    · simp
    · simp [F.map_comp]

private noncomputable def pushoutTailCocone {i₀ : I} (P : Under (F.obj i₀)) :
    Cocone (pushoutTailDiagram F P) where
  pt := pushout P.hom (c.ι.app i₀)
  ι :=
    { app u := pushout.desc (pushout.inl P.hom (c.ι.app i₀))
        (c.ι.app u.right ≫ pushout.inr P.hom (c.ι.app i₀)) (by
          rw [← Category.assoc, c.w u.hom, pushout.condition])
      naturality u v g := by
        apply pushout.hom_ext
        · change pushout.inl P.hom (F.map u.hom) ≫ _ = pushout.inl P.hom (F.map u.hom) ≫ _
          simp [pushoutTailDiagram]
        · change pushout.inr P.hom (F.map u.hom) ≫ _ = pushout.inr P.hom (F.map u.hom) ≫ _
          simp [pushoutTailDiagram, c.w_assoc] }

private noncomputable def isColimit_pushoutTailCocone [IsFiltered I]
    (hc : IsColimit c) {i₀ : I} (P : Under (F.obj i₀)) :
    IsColimit (pushoutTailCocone F c P) := by
  have hFinal : (Under.forget i₀).Final := inferInstance
  let hTail : IsColimit (c.whisker (Under.forget i₀)) :=
    (Functor.Final.isColimitWhiskerEquiv (Under.forget i₀) c).symm hc
  let u₀ : Under i₀ := Under.mk (𝟙 i₀)
  refine
    { desc s :=
        let sF : Cocone (Under.forget i₀ ⋙ F) :=
          { pt := s.pt
            ι :=
              { app u := pushout.inr P.hom (F.map u.hom) ≫ s.ι.app u
                naturality u v g := by
                  change F.map g.right ≫ pushout.inr P.hom (F.map v.hom) ≫ s.ι.app v =
                    (pushout.inr P.hom (F.map u.hom) ≫ s.ι.app u) ≫ 𝟙 _
                  rw [Category.comp_id, ← s.w g]
                  change F.map g.right ≫ pushout.inr P.hom (F.map v.hom) ≫ s.ι.app v =
                    pushout.inr P.hom (F.map u.hom) ≫
                      pushout.desc (pushout.inl P.hom (F.map v.hom))
                        (F.map g.right ≫ pushout.inr P.hom (F.map v.hom)) _ ≫ s.ι.app v
                  rw [pushout.inr_desc_assoc, Category.assoc] } }
        pushout.desc (pushout.inl P.hom (F.map u₀.hom) ≫ s.ι.app u₀) (hTail.desc sF) (by
          change P.hom ≫ (pushout.inl P.hom (F.map u₀.hom) ≫ s.ι.app u₀) = c.ι.app i₀ ≫ hTail.desc sF
          rw [← Category.assoc, pushout.condition, Category.assoc]
          have hu₀ : c.ι.app i₀ ≫ hTail.desc sF = pushout.inr P.hom (F.map u₀.hom) ≫ s.ι.app u₀ :=
            hTail.fac sF u₀
          rw [hu₀]
          change F.map (𝟙 i₀) ≫ _ = _
          rw [F.map_id, Category.id_comp])
      fac s u := by
        apply pushout.hom_ext
        · dsimp only [pushoutTailCocone, pushoutTailDiagram]
          rw [pushout.inl_desc_assoc, pushout.inl_desc]
          let g₀ : u₀ ⟶ u := Under.homMk u.hom (Category.id_comp u.hom)
          have hw := s.w g₀
          change pushout.desc (pushout.inl P.hom (F.map u.hom)) _ _ ≫ s.ι.app u = s.ι.app u₀ at hw
          rw [← hw, pushout.inl_desc_assoc]
        · dsimp only [pushoutTailCocone, pushoutTailDiagram]
          rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
          exact hTail.fac _ u
      uniq s m hm := by
        apply pushout.hom_ext
        · rw [pushout.inl_desc, ← hm u₀]
          change pushout.inl P.hom (c.ι.app i₀) ≫ m =
            pushout.inl P.hom (F.map u₀.hom) ≫
              pushout.desc (pushout.inl P.hom (c.ι.app i₀)) _ _ ≫ m
          rw [pushout.inl_desc_assoc]
        · rw [pushout.inr_desc]
          apply hTail.hom_ext
          intro u
          rw [hTail.fac]
          have hmu := hm u
          change pushout.desc (pushout.inl P.hom (c.ι.app i₀))
              (c.ι.app u.right ≫ pushout.inr P.hom (c.ι.app i₀)) _ ≫ m = s.ι.app u at hmu
          change c.ι.app u.right ≫ pushout.inr P.hom (c.ι.app i₀) ≫ m =
            pushout.inr P.hom (F.map u.hom) ≫ s.ι.app u
          rw [← hmu, pushout.inr_desc_assoc, Category.assoc] }

private theorem exists_factor_through_pushoutTail {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) {i₀ : I} (P : Under (F.obj i₀))
    {Q : C} [IsCardinalPresentable Q κ]
    (g : Q ⟶ ((Under.pushout (c.ι.app i₀)).obj P).right) :
    ∃ (j : I) (hij : i₀ ≤ j)
      (g' : Q ⟶ ((Under.pushout (F.map (homOfLE hij))).obj P).right),
      g' ≫ pushout.inl ((Under.pushout (F.map (homOfLE hij))).obj P).hom (c.ι.app j) ≫
          ((pushoutEqComp (c.w (homOfLE hij))).inv.app P).right = g := by
  let : IsFiltered I := isFiltered_of_isCardinalFiltered I κ
  obtain ⟨u, g', hg'⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    (isColimit_pushoutTailCocone F c hc P) g
  have hij : i₀ ≤ u.right := leOfHom u.hom
  have huEq : u.hom = homOfLE hij := Subsingleton.elim _ _
  have hObjEq : (pushoutTailDiagram F P).obj u =
      ((Under.pushout (F.map (homOfLE hij))).obj P).right := by
    change pushout P.hom (F.map u.hom) = pushout P.hom (F.map (homOfLE hij))
    rw [huEq]
  refine ⟨u.right, hij, g' ≫ eqToHom hObjEq, ?_⟩
  have hLeg : ∀ (u' : Under i₀) (hij' : i₀ ≤ u'.right)
      (hObj : (pushoutTailDiagram F P).obj u' = ((Under.pushout (F.map (homOfLE hij'))).obj P).right),
      (pushoutTailCocone F c P).ι.app u' =
        eqToHom hObj ≫
          pushout.inl ((Under.pushout (F.map (homOfLE hij'))).obj P).hom (c.ι.app u'.right) ≫
          ((pushoutEqComp (c.w (homOfLE hij'))).inv.app P).right := by
    rintro ⟨⟨⟨⟩⟩, j, h⟩ (hij' : i₀ ≤ j) hObj
    have : h = homOfLE hij' := Subsingleton.elim _ _
    subst this
    simp only [eqToHom_refl, Category.id_comp]
    apply pushout.hom_ext
    · change pushout.inl P.hom (F.map (homOfLE hij')) ≫
          pushout.desc (pushout.inl P.hom (c.ι.app i₀)) _ _ = _
      rw [pushout.inl_desc]
      exact (inl_pushoutEqComp_inv_right (c.w (homOfLE hij')) P).symm
    · change pushout.inr P.hom (F.map (homOfLE hij')) ≫
          pushout.desc _ (c.ι.app j ≫ pushout.inr P.hom (c.ι.app i₀)) _ =
        pushout.inr P.hom (F.map (homOfLE hij')) ≫
          pushout.inl (pushout.inr P.hom (F.map (homOfLE hij'))) (c.ι.app j) ≫
          ((pushoutEqComp (c.w (homOfLE hij'))).inv.app P).right
      rw [pushout.inr_desc, ← Category.assoc, pushout.condition, Category.assoc]
      exact congrArg (c.ι.app j ≫ ·)
        (Under.w ((pushoutEqComp (c.w (homOfLE hij'))).inv.app P)).symm
  rw [← hg', hLeg u hij hObjEq, Category.assoc]

end PushoutTail

/-! ### Section 4: Transfinite descent stages and prefixes along a well-order on `A` -/

section TransfiniteDescent

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
  {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C}
  {I : Type w} [PartialOrder I] (F : I ⥤ C) (c : Cocone F)
  (T : CellTree S c.pt A)

/-- Helper: natural isomorphism between restricted colimits along a diagram iso under `c.pt`,
reindexing `Set.Iio a` in `B` to `Set.Iio a.1` in `A`. -/
private noncomputable def baseChangeLatchingIso {B : Set A} (hB : IsLowerSet B)
    {idx : I} {G : B ⥤ Under (F.obj idx)}
    (baseIso : G ⋙ Under.pushout (c.ι.app idx) ≅ restrict T.diagram B) (a : B) :
    (Under.pushout (c.ι.app idx)).obj (colimit (restrict G (Set.Iio a))) ≅
      colimit (restrict T.diagram (Set.Iio a.1)) :=
  preservesColimitIso (Under.pushout (c.ι.app idx)) (restrict G (Set.Iio a)) ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerLeft
      (show Monotone ((↑) : Set.Iio a → B) from fun _ _ h ↦ h).functor baseIso) ≪≫
    predecessorColimitIso T.diagram hB a

private theorem ι_baseChangeLatchingIso_hom {B : Set A} (hB : IsLowerSet B)
    {idx : I} {G : B ⥤ Under (F.obj idx)}
    (baseIso : G ⋙ Under.pushout (c.ι.app idx) ≅ restrict T.diagram B)
    (a : B) (b : Set.Iio a) :
    (Under.pushout (c.ι.app idx)).map (colimit.ι (restrict G (Set.Iio a)) b) ≫
        (baseChangeLatchingIso F c T hB baseIso a).hom =
      baseIso.hom.app b.1 ≫
        colimit.ι (restrict T.diagram (Set.Iio a.1)) (predecessorOrderIso hB a b) := by
  dsimp only [baseChangeLatchingIso, Iso.trans_hom]
  rw [ι_preservesColimitIso_hom_assoc, HasColimit.ι_isoOfNatIso_hom_assoc]
  exact congrArg (baseIso.hom.app b.1 ≫ ·) (ι_predecessorColimitIso_hom T.diagram hB a b)

private theorem baseChangeLatchingIso_hom_latchingMap {B : Set A} (hB : IsLowerSet B)
    {idx : I} {G : B ⥤ Under (F.obj idx)}
    (baseIso : G ⋙ Under.pushout (c.ι.app idx) ≅ restrict T.diagram B) (a : B) :
    (baseChangeLatchingIso F c T hB baseIso a).hom ≫ latchingMap T.diagram a.1 =
      (Under.pushout (c.ι.app idx)).map (latchingMap G a) ≫ baseIso.hom.app a := by
  apply (isColimitOfPreserves (Under.pushout (c.ι.app idx))
    (colimit.isColimit (restrict G (Set.Iio a)))).hom_ext
  intro b
  change (Under.pushout (c.ι.app idx)).map (colimit.ι (restrict G (Set.Iio a)) b) ≫
      (baseChangeLatchingIso F c T hB baseIso a).hom ≫ latchingMap T.diagram a.1 =
    (Under.pushout (c.ι.app idx)).map (colimit.ι (restrict G (Set.Iio a)) b) ≫
      (Under.pushout (c.ι.app idx)).map (latchingMap G a) ≫ baseIso.hom.app a
  rw [← Category.assoc, ι_baseChangeLatchingIso_hom, Category.assoc, ι_latchingMap,
    ← Category.assoc, ← Functor.map_comp, ι_latchingMap]
  exact (baseIso.hom.naturality (homOfLE b.2.le : b.1 ⟶ a)).symm

/-- A descended cell tree on a lower subset `B ⊆ A` over root `F.obj idx`, with base-change
isomorphism to `restrict T.diagram B` compatible with attaching maps and cell maps. -/
private structure DescentStage (B : Set A) (hB : IsLowerSet B) where
  idx : I
  diagram : B ⥤ Under (F.obj idx)
  attach (a : B) : T.cellSource a.1 ⟶ (colimit (restrict diagram (Set.Iio a))).right
  cellMap (a : B) : T.cellTarget a.1 ⟶ (diagram.obj a).right
  isPushout (a : B) :
    IsPushout (T.cell a.1) (attach a) (cellMap a) (latchingMap diagram a).right
  baseIso : diagram ⋙ Under.pushout (c.ι.app idx) ≅ restrict T.diagram B
  attach_eq (a : B) :
    attach a ≫ pushout.inl (colimit (restrict diagram (Set.Iio a))).hom (c.ι.app idx) ≫
        (baseChangeLatchingIso F c T hB baseIso a).hom.right =
      T.attach a.1
  cellMap_eq (a : B) :
    cellMap a ≫ pushout.inl (diagram.obj a).hom (c.ι.app idx) ≫ (baseIso.hom.app a).right =
      T.cellMap a.1

/-- Change-of-root comparison from a lower stage `D` on `B` to a larger stage `D'` on `E`. -/
private structure StageTransition {B E : Set A} {hB : IsLowerSet B} {hE : IsLowerSet E}
    (hBE : B ⊆ E) (D : DescentStage F c T B hB) (D' : DescentStage F c T E hE) where
  le : D.idx ≤ D'.idx
  iso : D.diagram ⋙ Under.pushout (F.map (homOfLE le)) ≅ lowerStageInclusion hBE ⋙ D'.diagram
  baseIso_compat (a : B) :
    (pushoutEqComp (c.w (homOfLE le))).hom.app (D.diagram.obj a) ≫
        (Under.pushout (c.ι.app D'.idx)).map (iso.hom.app a) ≫
        D'.baseIso.hom.app ⟨a.1, hBE a.2⟩ =
      D.baseIso.hom.app a

/-- Rebase a `DescentStage` from `D.idx` forward along `h : D.idx ≤ j`. -/
private noncomputable def DescentStage.rebase {B : Set A} {hB : IsLowerSet B}
    (D : DescentStage F c T B hB) {j : I} (h : D.idx ≤ j) :
    DescentStage F c T B hB where
  idx := j
  diagram := D.diagram ⋙ Under.pushout (F.map (homOfLE h))
  attach a := D.attach a ≫
    pushout.inl (colimit (restrict D.diagram (Set.Iio a))).hom (F.map (homOfLE h)) ≫
    (preservesColimitIso (Under.pushout (F.map (homOfLE h)))
      (restrict D.diagram (Set.Iio a))).hom.right
  cellMap a := D.cellMap a ≫ pushout.inl (D.diagram.obj a).hom (F.map (homOfLE h))
  baseIso := Functor.isoWhiskerLeft D.diagram (pushoutEqComp (c.w (homOfLE h))).symm ≪≫ D.baseIso
  isPushout a := by
    let f := F.map (homOfLE h)
    let G' : B ⥤ Under (F.obj j) := D.diagram ⋙ Under.pushout f
    let colimIso : (Under.pushout f).obj (colimit (restrict D.diagram (Set.Iio a))) ≅
        colimit (restrict G' (Set.Iio a)) :=
      preservesColimitIso (Under.pushout f) (restrict D.diagram (Set.Iio a))
    have hColimLatch : colimIso.inv ≫ (Under.pushout f).map (latchingMap D.diagram a) =
        latchingMap G' a := by
      apply colimit.hom_ext
      intro b
      change colimit.ι (restrict D.diagram (Set.Iio a) ⋙ Under.pushout f) b ≫
          (preservesColimitIso (Under.pushout f) (restrict D.diagram (Set.Iio a))).inv ≫
          (Under.pushout f).map (latchingMap D.diagram a) = _
      rw [ι_preservesColimitIso_inv_assoc, ← Functor.map_comp, ι_latchingMap]
      exact (ι_latchingMap G' a b).symm
    let e := (Under.forget (F.obj j)).mapIso colimIso
    have hRootSq : IsPushout (latchingMap D.diagram a).right
        (pushout.inl (colimit (restrict D.diagram (Set.Iio a))).hom f)
        (pushout.inl (D.diagram.obj a).hom f)
        ((Under.pushout f).map (latchingMap D.diagram a)).right := by
      apply IsPushout.of_left _ (pushout.inl_desc _ _ _).symm (IsPushout.of_hasPushout _ _)
      rw [Under.w (latchingMap D.diagram a), pushout.inr_desc]
      exact IsPushout.of_hasPushout _ _
    have sq := (D.isPushout a).paste_vert hRootSq
    refine sq.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · dsimp only [e, Iso.refl_hom, Functor.mapIso_hom, Under.forget_map, f, colimIso]
      simp only [Category.id_comp, Category.assoc]
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · have h' : colimIso.hom ≫ latchingMap G' a =
          (Under.pushout f).map (latchingMap D.diagram a) := by
        rw [← hColimLatch, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).trans (congrArg Under.Hom.right h').symm
  attach_eq a := by
    let f := F.map (homOfLE h)
    let G' : B ⥤ Under (F.obj j) := D.diagram ⋙ Under.pushout f
    let baseIso' : G' ⋙ Under.pushout (c.ι.app j) ≅ restrict T.diagram B :=
      Functor.isoWhiskerLeft D.diagram (pushoutEqComp (c.w (homOfLE h))).symm ≪≫ D.baseIso
    let colimIso : (Under.pushout f).obj (colimit (restrict D.diagram (Set.Iio a))) ≅
        colimit (restrict G' (Set.Iio a)) :=
      preservesColimitIso (Under.pushout f) (restrict D.diagram (Set.Iio a))
    have hLatchCompat :
        (Under.pushout (c.ι.app j)).map colimIso.hom ≫
            (baseChangeLatchingIso F c T hB baseIso' a).hom =
          ((pushoutEqComp (c.w (homOfLE h))).inv.app (colimit (restrict D.diagram (Set.Iio a)))) ≫
            (baseChangeLatchingIso F c T hB D.baseIso a).hom := by
      apply (isColimitOfPreserves (Under.pushout f ⋙ Under.pushout (c.ι.app j))
        (colimit.isColimit (restrict D.diagram (Set.Iio a)))).hom_ext
      intro b
      change (Under.pushout (c.ι.app j)).map
          ((Under.pushout f).map (colimit.ι (restrict D.diagram (Set.Iio a)) b)) ≫
          (Under.pushout (c.ι.app j)).map colimIso.hom ≫
          (baseChangeLatchingIso F c T hB baseIso' a).hom =
        (Under.pushout (c.ι.app j)).map
          ((Under.pushout f).map (colimit.ι (restrict D.diagram (Set.Iio a)) b)) ≫
          ((pushoutEqComp (c.w (homOfLE h))).inv.app (colimit (restrict D.diagram (Set.Iio a)))) ≫
          (baseChangeLatchingIso F c T hB D.baseIso a).hom
      rw [← Category.assoc, ← Functor.map_comp]
      have hι : (Under.pushout f).map (colimit.ι (restrict D.diagram (Set.Iio a)) b) ≫
          colimIso.hom = colimit.ι (restrict G' (Set.Iio a)) b :=
        ι_preservesColimitIso_hom (Under.pushout f) (restrict D.diagram (Set.Iio a)) b
      rw [hι, ι_baseChangeLatchingIso_hom]
      have hNat := (pushoutEqComp (c.w (homOfLE h))).inv.naturality
        (colimit.ι (restrict D.diagram (Set.Iio a)) b)
      change ((Under.pushout (c.ι.app j)).map ((Under.pushout f).map _)) ≫
          (pushoutEqComp (c.w (homOfLE h))).inv.app _ =
        (pushoutEqComp (c.w (homOfLE h))).inv.app _ ≫ (Under.pushout (c.ι.app D.idx)).map _ at hNat
      rw [← Category.assoc, hNat, Category.assoc, ι_baseChangeLatchingIso_hom]
      dsimp only [baseIso', Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom]
      simp [Category.assoc]
    have hComp := congrArg Under.Hom.right hLatchCompat
    change ((Under.pushout (c.ι.app j)).map colimIso.hom).right ≫
        (baseChangeLatchingIso F c T hB baseIso' a).hom.right =
      ((pushoutEqComp (c.w (homOfLE h))).inv.app _).right ≫
        (baseChangeLatchingIso F c T hB D.baseIso a).hom.right at hComp
    calc
      (D.attach a ≫ pushout.inl _ f ≫ colimIso.hom.right) ≫
          pushout.inl _ (c.ι.app j) ≫ (baseChangeLatchingIso F c T hB baseIso' a).hom.right
          = D.attach a ≫ pushout.inl _ f ≫
              (colimIso.hom.right ≫ pushout.inl _ (c.ι.app j)) ≫
              (baseChangeLatchingIso F c T hB baseIso' a).hom.right := by
            simp only [Category.assoc]
      _ = D.attach a ≫ pushout.inl _ f ≫
              (pushout.inl _ (c.ι.app j) ≫
                ((Under.pushout (c.ι.app j)).map colimIso.hom).right) ≫
              (baseChangeLatchingIso F c T hB baseIso' a).hom.right := by
            rw [← inl_pushout_map_right (c.ι.app j) colimIso.hom]
      _ = D.attach a ≫ (pushout.inl _ f ≫ pushout.inl _ (c.ι.app j) ≫
              ((pushoutEqComp (c.w (homOfLE h))).inv.app _).right) ≫
              (baseChangeLatchingIso F c T hB D.baseIso a).hom.right := by
            dsimp only [f]
            simp only [Category.assoc, hComp]
      _ = D.attach a ≫ pushout.inl _ (c.ι.app D.idx) ≫
              (baseChangeLatchingIso F c T hB D.baseIso a).hom.right := by
            dsimp only [f]
            rw [inl_pushoutEqComp_inv_right (c.w (homOfLE h))]
      _ = T.attach a.1 := D.attach_eq a
  cellMap_eq a := by
    change (D.cellMap a ≫ pushout.inl (D.diagram.obj a).hom (F.map (homOfLE h))) ≫
        pushout.inl ((Under.pushout (F.map (homOfLE h))).obj (D.diagram.obj a)).hom (c.ι.app j) ≫
        ((pushoutEqComp (c.w (homOfLE h))).inv.app (D.diagram.obj a)).right ≫
        (D.baseIso.hom.app a).right = T.cellMap a.1
    rw [Category.assoc, inl_pushoutEqComp_inv_right_assoc (c.w (homOfLE h)) (D.diagram.obj a)]
    exact D.cellMap_eq a

/-- Output of gluing a `κ`-small coherent family of `DescentStage`s. -/
private structure GluedStages {J : Type w} {stage : J → Set A} {hLower : ∀ j, IsLowerSet (stage j)}
    {E : Set A} (hE : IsLowerSet E) (hSub : ∀ j, stage j ⊆ E)
    (D : ∀ j, DescentStage F c T (stage j) (hLower j))
    [LinearOrder J] {hMono : Monotone stage}
    (tr : ∀ {j k : J} (h : j ≤ k), StageTransition F c T (hMono h) (D j) (D k)) where
  glued : DescentStage F c T E hE
  toGlued (j : J) : StageTransition F c T (hSub j) (D j) glued
  toGlued_comp {j k : J} (h : j ≤ k) (a : stage j) :
    (pushoutEqComp (F.map_comp (homOfLE (tr h).le) (homOfLE (toGlued k).le)).symm).hom.app
        ((D j).diagram.obj a) ≫
      (Under.pushout (F.map (homOfLE (toGlued k).le))).map ((tr h).iso.hom.app a) ≫
      (toGlued k).iso.hom.app ⟨a.1, hMono h a.2⟩ =
    (toGlued j).iso.hom.app a

section GlueStages

private def glueSubStage {J : Type w} (stage : J → Set A) (E : Set A) (j : J) : Set E :=
  { a : E | a.1 ∈ stage j }

private def glueToStage {J : Type w} {stage : J → Set A} {E : Set A}
    (hSub : ∀ j, stage j ⊆ E) (j : J) : glueSubStage stage E j ≃o stage j where
  toFun a := ⟨a.1.1, a.2⟩
  invFun a := ⟨⟨a.1, hSub j a.2⟩, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def glueMaxIdx {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} {stage : J → Set A} {hLower : ∀ j, IsLowerSet (stage j)}
    (hJ : HasCardinalLT J κ) (D : ∀ j, DescentStage F c T (stage j) (hLower j)) : I :=
  IsCardinalFiltered.max (fun j : J ↦ (D j).idx) hJ

private theorem glueLeMax {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} {stage : J → Set A} {hLower : ∀ j, IsLowerSet (stage j)}
    (hJ : HasCardinalLT J κ) (D : ∀ j, DescentStage F c T (stage j) (hLower j)) (j : J) :
    (D j).idx ≤ glueMaxIdx F c T hJ D :=
  leOfHom (IsCardinalFiltered.toMax (fun j : J ↦ (D j).idx) hJ j)

private noncomputable def glueRebase {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} {stage : J → Set A} {hLower : ∀ j, IsLowerSet (stage j)}
    (hJ : HasCardinalLT J κ) (D : ∀ j, DescentStage F c T (stage j) (hLower j)) (j : J) :
    DescentStage F c T (stage j) (hLower j) :=
  (D j).rebase F c T (glueLeMax F c T hJ D j)

private noncomputable def glueDiagE {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} {stage : J → Set A} {hLower : ∀ j, IsLowerSet (stage j)}
    {E : Set A} (hJ : HasCardinalLT J κ) (hSub : ∀ j, stage j ⊆ E)
    (D : ∀ j, DescentStage F c T (stage j) (hLower j)) (j : J) :
    glueSubStage stage E j ⥤ Under (F.obj (glueMaxIdx F c T hJ D)) :=
  (glueToStage hSub j).monotone.functor ⋙ (glueRebase F c T hJ D j).diagram

private noncomputable def glueTransE {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} [LinearOrder J] {stage : J → Set A} {hMono : Monotone stage}
    {hLower : ∀ j, IsLowerSet (stage j)} {E : Set A} (hJ : HasCardinalLT J κ)
    (hSub : ∀ j, stage j ⊆ E) (D : ∀ j, DescentStage F c T (stage j) (hLower j))
    (tr : ∀ {j k : J} (h : j ≤ k), StageTransition F c T (hMono h) (D j) (D k))
    {j k : J} (h : j ≤ k) :
    glueDiagE F c T hJ hSub D j ≅
      lowerStageInclusion (show glueSubStage stage E j ⊆ glueSubStage stage E k from
        fun _ ha ↦ hMono h ha) ⋙
        glueDiagE F c T hJ hSub D k :=
  NatIso.ofComponents
    (fun a ↦
      ((pushoutEqComp (F.map_comp (homOfLE (tr h).le)
          (homOfLE (glueLeMax F c T hJ D k))).symm).app
        ((D j).diagram.obj (glueToStage hSub j a))) ≪≫
        (Under.pushout (F.map (homOfLE (glueLeMax F c T hJ D k)))).mapIso
          ((tr h).iso.app (glueToStage hSub j a)))
    (fun {a b} f ↦ by
      have hab : glueToStage hSub j a ≤ glueToStage hSub j b := leOfHom f
      dsimp only [glueDiagE, glueRebase, DescentStage.rebase, Iso.trans_hom, Functor.mapIso_hom,
        Functor.comp_map]
      have hComp : F.map (homOfLE (tr h).le) ≫
          F.map (homOfLE (glueLeMax F c T hJ D k)) =
          F.map (homOfLE (glueLeMax F c T hJ D j)) :=
        (F.map_comp (homOfLE (tr h).le) (homOfLE (glueLeMax F c T hJ D k))).symm
      have hNat1 := (pushoutEqComp hComp).hom.naturality ((D j).diagram.map (homOfLE hab))
      have hNat2 := (tr h).iso.hom.naturality
        (homOfLE hab : glueToStage hSub j a ⟶ glueToStage hSub j b)
      change (Under.pushout (F.map (homOfLE (glueLeMax F c T hJ D j)))).map
            ((D j).diagram.map (homOfLE hab)) ≫
          ((pushoutEqComp hComp).hom.app _ ≫ (Under.pushout _).map ((tr h).iso.hom.app _)) =
        ((pushoutEqComp hComp).hom.app _ ≫ (Under.pushout _).map ((tr h).iso.hom.app _)) ≫
          (Under.pushout _).map ((D k).diagram.map (homOfLE hab))
      rw [← Category.assoc, hNat1, Category.assoc, Category.assoc, Functor.comp_map,
        ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (_ ≫ (Under.pushout _).map ·) hNat2)

private theorem glueTransE_comp {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} [LinearOrder J] {stage : J → Set A} {hMono : Monotone stage}
    {hLower : ∀ j, IsLowerSet (stage j)} {E : Set A} (hJ : HasCardinalLT J κ)
    (hSub : ∀ j, stage j ⊆ E) (D : ∀ j, DescentStage F c T (stage j) (hLower j))
    (tr : ∀ {j k : J} (h : j ≤ k), StageTransition F c T (hMono h) (D j) (D k))
    (tr_comp : ∀ {j k l : J} (h₁ : j ≤ k) (h₂ : k ≤ l) (a : stage j),
      (pushoutEqComp (F.map_comp (homOfLE (tr h₁).le) (homOfLE (tr h₂).le)).symm).hom.app
          ((D j).diagram.obj a) ≫
        (Under.pushout (F.map (homOfLE (tr h₂).le))).map ((tr h₁).iso.hom.app a) ≫
        (tr h₂).iso.hom.app ⟨a.1, hMono h₁ a.2⟩ =
      (tr (h₁.trans h₂)).iso.hom.app a)
    {j k l : J} (h₁ : j ≤ k) (h₂ : k ≤ l) (a : glueSubStage stage E j) :
    (glueTransE F c T hJ hSub D tr h₁).hom.app a ≫
        (glueTransE F c T hJ hSub D tr h₂).hom.app ⟨a.1, hMono h₁ a.2⟩ =
      (glueTransE F c T hJ hSub D tr (h₁.trans h₂)).hom.app a := by
  let P := (D j).diagram.obj (glueToStage hSub j a)
  let hLe := glueLeMax F c T hJ D
  let f₁ := F.map (homOfLE (tr h₁).le)
  let f₂ := F.map (homOfLE (tr h₂).le)
  let f₃ := F.map (homOfLE (hLe l))
  let f₁₂ := F.map (homOfLE (tr (h₁.trans h₂)).le)
  let f₂₃ := F.map (homOfLE (hLe k))
  let f₁₂₃ := F.map (homOfLE (hLe j))
  have h12 : f₁ ≫ f₂ = f₁₂ := (F.map_comp (homOfLE (tr h₁).le) (homOfLE (tr h₂).le)).symm
  have h23 : f₂ ≫ f₃ = f₂₃ := (F.map_comp (homOfLE (tr h₂).le) (homOfLE (hLe l))).symm
  have h12_3 : f₁₂ ≫ f₃ = f₁₂₃ := (F.map_comp (homOfLE (tr (h₁.trans h₂)).le) (homOfLE (hLe l))).symm
  have h1_23 : f₁ ≫ f₂₃ = f₁₂₃ := (F.map_comp (homOfLE (tr h₁).le) (homOfLE (hLe k))).symm
  dsimp only [glueTransE, NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom]
  have hNat := (pushoutEqComp h23).hom.naturality ((tr h₁).iso.hom.app (glueToStage hSub j a))
  change ((pushoutEqComp h1_23).hom.app P ≫ (Under.pushout f₂₃).map ((tr h₁).iso.hom.app _)) ≫
      ((pushoutEqComp h23).hom.app _ ≫ (Under.pushout f₃).map ((tr h₂).iso.hom.app _)) =
    (pushoutEqComp h12_3).hom.app P ≫ (Under.pushout f₃).map ((tr (h₁.trans h₂)).iso.hom.app _)
  rw [Category.assoc, ← Category.assoc ((Under.pushout f₂₃).map _), hNat,
    ← Category.assoc, ← Category.assoc ((pushoutEqComp h1_23).hom.app P)]
  change (((pushoutEqComp h1_23).hom.app P ≫ (pushoutEqComp h23).hom.app ((Under.pushout f₁).obj P)) ≫ _) ≫ _ = _
  rw [← pushoutEqComp_assoc h12 h23 h12_3 h1_23 P, Category.assoc, Category.assoc,
    Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (_ ≫ (Under.pushout f₃).map ·) (tr_comp h₁ h₂ (glueToStage hSub j a))

private noncomputable def glueLowerDiagram {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} [LinearOrder J] [WellFoundedLT J] {stage : J → Set A} {hMono : Monotone stage}
    {hLower : ∀ j, IsLowerSet (stage j)} {E : Set A} (hJ : HasCardinalLT J κ)
    (hSub : ∀ j, stage j ⊆ E) (hCover : ∀ a : E, ∃ j, a.1 ∈ stage j)
    (D : ∀ j, DescentStage F c T (stage j) (hLower j))
    (tr : ∀ {j k : J} (h : j ≤ k), StageTransition F c T (hMono h) (D j) (D k))
    (tr_comp : ∀ {j k l : J} (h₁ : j ≤ k) (h₂ : k ≤ l) (a : stage j),
      (pushoutEqComp (F.map_comp (homOfLE (tr h₁).le) (homOfLE (tr h₂).le)).symm).hom.app
          ((D j).diagram.obj a) ≫
        (Under.pushout (F.map (homOfLE (tr h₂).le))).map ((tr h₁).iso.hom.app a) ≫
        (tr h₂).iso.hom.app ⟨a.1, hMono h₁ a.2⟩ =
      (tr (h₁.trans h₂)).iso.hom.app a) :
    LowerStageDiagram (glueSubStage stage E)
      (Under (F.obj (glueMaxIdx F c T hJ D))) where
  monotone _ _ h _ ha := hMono h ha
  isLower j _ _ hab hb := hLower j hab hb
  cover := hCover
  diagram := glueDiagE F c T hJ hSub D
  transition h := glueTransE F c T hJ hSub D tr h
  transition_comp h₁ h₂ a := glueTransE_comp F c T hJ hSub D tr tr_comp h₁ h₂ a

private theorem glueBaseCompat {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} [LinearOrder J] {stage : J → Set A} {hMono : Monotone stage}
    {hLower : ∀ j, IsLowerSet (stage j)} {E : Set A} (hJ : HasCardinalLT J κ)
    (hSub : ∀ j, stage j ⊆ E) (D : ∀ j, DescentStage F c T (stage j) (hLower j))
    (tr : ∀ {j k : J} (h : j ≤ k), StageTransition F c T (hMono h) (D j) (D k))
    {j k : J} (h : j ≤ k) (a : glueSubStage stage E j) :
    (Under.pushout (c.ι.app (glueMaxIdx F c T hJ D))).map
        ((glueTransE F c T hJ hSub D tr h).hom.app a) ≫
        (glueRebase F c T hJ D k).baseIso.hom.app
          (glueToStage hSub k ⟨a.1, hMono h a.2⟩) =
      (glueRebase F c T hJ D j).baseIso.hom.app (glueToStage hSub j a) := by
  let i₀ := glueMaxIdx F c T hJ D
  let hLe := glueLeMax F c T hJ D
  let P := (D j).diagram.obj (glueToStage hSub j a)
  dsimp only [glueTransE, NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom,
    glueRebase, DescentStage.rebase, Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app]
  have hAssoc := pushoutEqComp_assoc
    (F.map_comp (homOfLE (tr h).le) (homOfLE (hLe k))).symm
    (c.w (homOfLE (hLe k)))
    (c.w (homOfLE (hLe j)))
    (c.w (homOfLE (tr h).le)) P
  have hStep : (pushoutEqComp (c.w (homOfLE (hLe j)))).hom.app P ≫
      (Under.pushout (c.ι.app i₀)).map
        ((pushoutEqComp (F.map_comp (homOfLE (tr h).le) (homOfLE (hLe k))).symm).hom.app P) ≫
      (Under.pushout (c.ι.app i₀)).map ((Under.pushout (F.map (homOfLE (hLe k)))).map
        ((tr h).iso.hom.app (glueToStage hSub j a))) ≫
      (pushoutEqComp (c.w (homOfLE (hLe k)))).inv.app ((D k).diagram.obj _) ≫
      (D k).baseIso.hom.app _ = (D j).baseIso.hom.app _ := by
    rw [← Category.assoc ((pushoutEqComp (c.w (homOfLE (hLe j)))).hom.app P), hAssoc,
      Category.assoc]
    have hNat := (pushoutEqComp (c.w (homOfLE (hLe k)))).inv.naturality
      ((tr h).iso.hom.app (glueToStage hSub j a))
    have hSwap : (Under.pushout (c.ι.app i₀)).map
        ((Under.pushout (F.map (homOfLE (hLe k)))).map ((tr h).iso.hom.app (glueToStage hSub j a))) ≫
        (pushoutEqComp (c.w (homOfLE (hLe k)))).inv.app ((D k).diagram.obj _) =
      (pushoutEqComp (c.w (homOfLE (hLe k)))).inv.app ((Under.pushout (F.map (homOfLE (tr h).le))).obj P) ≫
        (Under.pushout (c.ι.app (D k).idx)).map ((tr h).iso.hom.app (glueToStage hSub j a)) :=
      hNat
    rw [← Category.assoc ((Under.pushout (c.ι.app i₀)).map _), hSwap,
      Category.assoc, Iso.hom_inv_id_app_assoc]
    exact (tr h).baseIso_compat (glueToStage hSub j a)
  have hFinal := congrArg ((pushoutEqComp (c.w (homOfLE (hLe j)))).inv.app P ≫ ·) hStep
  rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] at hFinal
  rw [Functor.map_comp, Category.assoc]
  exact hFinal

private noncomputable def glueBaseIsoE {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} [LinearOrder J] [WellFoundedLT J] {stage : J → Set A} {hMono : Monotone stage}
    {hLower : ∀ j, IsLowerSet (stage j)} {E : Set A} (hJ : HasCardinalLT J κ)
    (hSub : ∀ j, stage j ⊆ E) (hCover : ∀ a : E, ∃ j, a.1 ∈ stage j)
    (D : ∀ j, DescentStage F c T (stage j) (hLower j))
    (tr : ∀ {j k : J} (h : j ≤ k), StageTransition F c T (hMono h) (D j) (D k))
    (tr_comp : ∀ {j k l : J} (h₁ : j ≤ k) (h₂ : k ≤ l) (a : stage j),
      (pushoutEqComp (F.map_comp (homOfLE (tr h₁).le) (homOfLE (tr h₂).le)).symm).hom.app
          ((D j).diagram.obj a) ≫
        (Under.pushout (F.map (homOfLE (tr h₂).le))).map ((tr h₁).iso.hom.app a) ≫
        (tr h₂).iso.hom.app ⟨a.1, hMono h₁ a.2⟩ =
      (tr (h₁.trans h₂)).iso.hom.app a) :
    (glueLowerDiagram F c T hJ hSub hCover D tr tr_comp).assemble ⋙
        Under.pushout (c.ι.app (glueMaxIdx F c T hJ D)) ≅
      restrict T.diagram E := by
  let i₀ := glueMaxIdx F c T hJ D
  let L := glueLowerDiagram F c T hJ hSub hCover D tr tr_comp
  refine NatIso.ofComponents
    (fun a ↦
      (Under.pushout (c.ι.app i₀)).mapIso ((L.restrictIso (L.first a)).app (L.firstVertex a)) ≪≫
        (glueRebase F c T hJ D (L.first a)).baseIso.app
          (glueToStage hSub (L.first a) (L.firstVertex a)))
    (fun {a b} f ↦ by
      have hab : a ≤ b := leOfHom f
      let j := L.first a
      let k := L.first b
      have hjk : j ≤ k := L.first_mono hab
      have ha_k : a ∈ glueSubStage stage E k := hLower k hab (L.mem_first b)
      change (Under.pushout (c.ι.app i₀)).map (L.assemble.map (homOfLE hab)) ≫
          (Under.pushout (c.ι.app i₀)).map ((L.restrictIso k).hom.app (L.firstVertex b)) ≫
          (glueRebase F c T hJ D k).baseIso.hom.app
            (glueToStage hSub k (L.firstVertex b)) =
        ((Under.pushout (c.ι.app i₀)).map ((L.restrictIso j).hom.app (L.firstVertex a)) ≫
          (glueRebase F c T hJ D j).baseIso.hom.app
            (glueToStage hSub j (L.firstVertex a))) ≫
          T.diagram.map (homOfLE hab)
      have hNatR := (L.restrictIso k).hom.naturality
        (homOfLE hab : (⟨a, ha_k⟩ : glueSubStage stage E k) ⟶ L.firstVertex b)
      have hR : (L.restrictIso j).hom.app (L.firstVertex a) ≫
          (glueTransE F c T hJ hSub D tr hjk).hom.app (L.firstVertex a) =
          (L.restrictIso k).hom.app ⟨a, ha_k⟩ :=
        L.restrictIso_hom_app_transition hjk (L.firstVertex a)
      rw [← Category.assoc, ← Functor.map_comp]
      change (Under.pushout (c.ι.app i₀)).map
          ((restrict L.assemble (glueSubStage stage E k)).map
              (homOfLE hab : (⟨a, ha_k⟩ : glueSubStage stage E k) ⟶ _) ≫
            (L.restrictIso k).hom.app (L.firstVertex b)) ≫ _ = _
      rw [hNatR, Functor.map_comp, Category.assoc]
      have hBaseNat : (Under.pushout (c.ι.app i₀)).map
          ((glueRebase F c T hJ D k).diagram.map
            (homOfLE hab : glueToStage hSub k ⟨a, ha_k⟩ ⟶
              glueToStage hSub k (L.firstVertex b))) ≫
          (glueRebase F c T hJ D k).baseIso.hom.app
            (glueToStage hSub k (L.firstVertex b)) =
        (glueRebase F c T hJ D k).baseIso.hom.app
            (glueToStage hSub k ⟨a, ha_k⟩) ≫ T.diagram.map (homOfLE hab) :=
        (glueRebase F c T hJ D k).baseIso.hom.naturality
          (homOfLE hab : glueToStage hSub k ⟨a, ha_k⟩ ⟶
            glueToStage hSub k (L.firstVertex b))
      change (Under.pushout (c.ι.app i₀)).map ((L.restrictIso k).hom.app ⟨a, ha_k⟩) ≫
          ((Under.pushout (c.ι.app i₀)).map
            ((glueRebase F c T hJ D k).diagram.map
              (homOfLE hab : glueToStage hSub k ⟨a, ha_k⟩ ⟶
                glueToStage hSub k (L.firstVertex b))) ≫
            (glueRebase F c T hJ D k).baseIso.hom.app
              (glueToStage hSub k (L.firstVertex b))) = _
      rw [hBaseNat, ← hR, Functor.map_comp, Category.assoc, Category.assoc,
        ← Category.assoc ((Under.pushout (c.ι.app i₀)).map
          ((glueTransE F c T hJ hSub D tr hjk).hom.app (L.firstVertex a)))]
      change (Under.pushout (c.ι.app i₀)).map ((L.restrictIso j).hom.app (L.firstVertex a)) ≫
          ((Under.pushout (c.ι.app i₀)).map
              ((glueTransE F c T hJ hSub D tr hjk).hom.app (L.firstVertex a)) ≫
            (glueRebase F c T hJ D k).baseIso.hom.app
              (glueToStage hSub k ⟨(L.firstVertex a).1, hMono hjk (L.firstVertex a).2⟩)) ≫
          T.diagram.map (homOfLE hab) = _
      rw [glueBaseCompat F c T hJ hSub D tr hjk (L.firstVertex a)])

private theorem glueBaseAtStage {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} [LinearOrder J] [WellFoundedLT J] {stage : J → Set A} {hMono : Monotone stage}
    {hLower : ∀ j, IsLowerSet (stage j)} {E : Set A} (hJ : HasCardinalLT J κ)
    (hSub : ∀ j, stage j ⊆ E) (hCover : ∀ a : E, ∃ j, a.1 ∈ stage j)
    (D : ∀ j, DescentStage F c T (stage j) (hLower j))
    (tr : ∀ {j k : J} (h : j ≤ k), StageTransition F c T (hMono h) (D j) (D k))
    (tr_comp : ∀ {j k l : J} (h₁ : j ≤ k) (h₂ : k ≤ l) (a : stage j),
      (pushoutEqComp (F.map_comp (homOfLE (tr h₁).le) (homOfLE (tr h₂).le)).symm).hom.app
          ((D j).diagram.obj a) ≫
        (Under.pushout (F.map (homOfLE (tr h₂).le))).map ((tr h₁).iso.hom.app a) ≫
        (tr h₂).iso.hom.app ⟨a.1, hMono h₁ a.2⟩ =
      (tr (h₁.trans h₂)).iso.hom.app a)
    (j : J) (a : glueSubStage stage E j) :
    (Under.pushout (c.ι.app (glueMaxIdx F c T hJ D))).map
        (((glueLowerDiagram F c T hJ hSub hCover D tr tr_comp).restrictIso j).hom.app a) ≫
        (glueRebase F c T hJ D j).baseIso.hom.app (glueToStage hSub j a) =
      (glueBaseIsoE F c T hJ hSub hCover D tr tr_comp).hom.app a.1 := by
  let i₀ := glueMaxIdx F c T hJ D
  let L := glueLowerDiagram F c T hJ hSub hCover D tr tr_comp
  have hR : (L.restrictIso (L.first a.1)).hom.app (L.firstVertex a.1) ≫
      (glueTransE F c T hJ hSub D tr (L.first_le a.2)).hom.app (L.firstVertex a.1) =
      (L.restrictIso j).hom.app a :=
    L.restrictIso_hom_app_transition (L.first_le a.2) (L.firstVertex a.1)
  change _ = (Under.pushout (c.ι.app i₀)).map ((L.restrictIso (L.first a.1)).hom.app (L.firstVertex a.1)) ≫
      (glueRebase F c T hJ D (L.first a.1)).baseIso.hom.app
        (glueToStage hSub (L.first a.1) (L.firstVertex a.1))
  rw [← glueBaseCompat F c T hJ hSub D tr (L.first_le a.2) (L.firstVertex a.1),
    ← Category.assoc, ← Functor.map_comp, hR]
  rfl

private noncomputable def glueGluedStage {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} [LinearOrder J] [WellFoundedLT J] (hJ : HasCardinalLT J κ)
    (stage : J → Set A) (hMono : Monotone stage) (hLower : ∀ j, IsLowerSet (stage j))
    {E : Set A} (hE : IsLowerSet E) (hSub : ∀ j, stage j ⊆ E)
    (hCover : ∀ a : E, ∃ j, a.1 ∈ stage j)
    (D : ∀ j, DescentStage F c T (stage j) (hLower j))
    (tr : ∀ {j k : J} (h : j ≤ k), StageTransition F c T (hMono h) (D j) (D k))
    (tr_comp : ∀ {j k l : J} (h₁ : j ≤ k) (h₂ : k ≤ l) (a : stage j),
      (pushoutEqComp (F.map_comp (homOfLE (tr h₁).le) (homOfLE (tr h₂).le)).symm).hom.app
          ((D j).diagram.obj a) ≫
        (Under.pushout (F.map (homOfLE (tr h₂).le))).map ((tr h₁).iso.hom.app a) ≫
        (tr h₂).iso.hom.app ⟨a.1, hMono h₁ a.2⟩ =
      (tr (h₁.trans h₂)).iso.hom.app a) :
    DescentStage F c T E hE := by
  let i₀ := glueMaxIdx F c T hJ D
  let DR := glueRebase F c T hJ D
  let toStage := glueToStage hSub
  let L := glueLowerDiagram F c T hJ hSub hCover D tr tr_comp
  let G_E : E ⥤ Under (F.obj i₀) := L.assemble
  let baseIsoE := glueBaseIsoE F c T hJ hSub hCover D tr tr_comp
  have hBaseAtStage := glueBaseAtStage F c T hJ hSub hCover D tr tr_comp
  let predOrd (a : E) : Set.Iio a ≃o Set.Iio (toStage (L.first a) (L.firstVertex a)) :=
    { toFun b := ⟨⟨b.1.1, hLower (L.first a) b.2.le (L.mem_first a)⟩, b.2⟩
      invFun b := ⟨⟨b.1.1, hSub (L.first a) b.1.2⟩, b.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  let predDiagIso (a : E) :
      restrict G_E (Set.Iio a) ≅
        (predOrd a).equivalence.functor ⋙
          restrict (DR (L.first a)).diagram (Set.Iio (toStage (L.first a) (L.firstVertex a))) :=
    NatIso.ofComponents
      (fun b ↦ (L.restrictIso (L.first a)).app ⟨b.1, hLower (L.first a) b.2.le (L.mem_first a)⟩)
      (fun {b₁ b₂} f ↦ (L.restrictIso (L.first a)).hom.naturality
        (homOfLE (leOfHom f) : (⟨b₁.1, _⟩ : glueSubStage stage E (L.first a)) ⟶ ⟨b₂.1, _⟩))
  let predColimIso (a : E) :
      colimit (restrict G_E (Set.Iio a)) ≅
        colimit (restrict (DR (L.first a)).diagram
          (Set.Iio (toStage (L.first a) (L.firstVertex a)))) :=
    HasColimit.isoOfEquivalence (predOrd a).equivalence (predDiagIso a).symm
  have hPredColim_ι (a : E) (b : Set.Iio a) :
      colimit.ι (restrict G_E (Set.Iio a)) b ≫ (predColimIso a).hom =
        (L.restrictIso (L.first a)).hom.app ⟨b.1, hLower (L.first a) b.2.le (L.mem_first a)⟩ ≫
          colimit.ι (restrict (DR (L.first a)).diagram _) (predOrd a b) :=
    HasColimit.ι_isoOfEquivalence_hom (predOrd a).equivalence (predDiagIso a).symm b
  have hPredLatch (a : E) :
      (predColimIso a).hom ≫ latchingMap (DR (L.first a)).diagram (toStage (L.first a) (L.firstVertex a)) =
        latchingMap G_E a ≫ (L.restrictIso (L.first a)).hom.app (L.firstVertex a) := by
    apply colimit.hom_ext
    intro b
    rw [← Category.assoc, hPredColim_ι, Category.assoc, ι_latchingMap, ι_latchingMap_assoc]
    exact ((L.restrictIso (L.first a)).hom.naturality
      (homOfLE b.2.le : (⟨b.1, _⟩ : glueSubStage stage E (L.first a)) ⟶ L.firstVertex a)).symm
  have hPredBase (a : E) :
      (Under.pushout (c.ι.app i₀)).map (predColimIso a).hom ≫
          (baseChangeLatchingIso F c T (hLower (L.first a)) (DR (L.first a)).baseIso
            (toStage (L.first a) (L.firstVertex a))).hom =
        (baseChangeLatchingIso F c T hE baseIsoE a).hom := by
    apply (isColimitOfPreserves (Under.pushout (c.ι.app i₀))
      (colimit.isColimit (restrict G_E (Set.Iio a)))).hom_ext
    intro b
    change (Under.pushout (c.ι.app i₀)).map (colimit.ι (restrict G_E (Set.Iio a)) b) ≫
        (Under.pushout (c.ι.app i₀)).map (predColimIso a).hom ≫ _ =
      (Under.pushout (c.ι.app i₀)).map (colimit.ι (restrict G_E (Set.Iio a)) b) ≫ _
    rw [← Category.assoc, ← Functor.map_comp, hPredColim_ι, Functor.map_comp, Category.assoc,
      ι_baseChangeLatchingIso_hom, ι_baseChangeLatchingIso_hom, ← Category.assoc]
    change ((Under.pushout (c.ι.app i₀)).map
        ((L.restrictIso (L.first a)).hom.app ⟨b.1, hLower (L.first a) b.2.le (L.mem_first a)⟩) ≫
        (DR (L.first a)).baseIso.hom.app
          (toStage (L.first a) ⟨b.1, hLower (L.first a) b.2.le (L.mem_first a)⟩)) ≫ _ = _
    rw [hBaseAtStage (L.first a) ⟨b.1, hLower (L.first a) b.2.le (L.mem_first a)⟩]
    rfl
  exact
    { idx := i₀
      diagram := G_E
      attach a := (DR (L.first a)).attach (toStage (L.first a) (L.firstVertex a)) ≫
        (predColimIso a).inv.right
      cellMap a := (DR (L.first a)).cellMap (toStage (L.first a) (L.firstVertex a)) ≫
        ((L.restrictIso (L.first a)).inv.app (L.firstVertex a)).right
      isPushout a := by
        let e₁ := (Under.forget (F.obj i₀)).mapIso (predColimIso a).symm
        let e₂ := (Under.forget (F.obj i₀)).mapIso
          ((L.restrictIso (L.first a)).app (L.firstVertex a)).symm
        refine ((DR (L.first a)).isPushout (toStage (L.first a) (L.firstVertex a))).of_iso
          (Iso.refl _) (Iso.refl _) e₁ e₂
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          (by simp [e₁]) (by simp [e₂]) ?_
        have hInv : (predColimIso a).inv ≫ latchingMap G_E a =
            latchingMap (DR (L.first a)).diagram (toStage (L.first a) (L.firstVertex a)) ≫
              (L.restrictIso (L.first a)).inv.app (L.firstVertex a) := by
          rw [Iso.inv_comp_eq, ← Category.assoc, hPredLatch a, Category.assoc,
            Iso.hom_inv_id_app]
          exact (Category.comp_id _).symm
        exact (congrArg Under.Hom.right hInv).symm
      baseIso := baseIsoE
      attach_eq a := by
        have hMapPred := congrArg Under.Hom.right (hPredBase a)
        have hEqInv : (predColimIso a).inv.right ≫ pushout.inl _ (c.ι.app i₀) ≫
            (baseChangeLatchingIso F c T hE baseIsoE a).hom.right =
            pushout.inl _ (c.ι.app i₀) ≫
              (baseChangeLatchingIso F c T (hLower (L.first a)) (DR (L.first a)).baseIso
                (toStage (L.first a) (L.firstVertex a))).hom.right := by
          rw [← Category.assoc, ← inl_pushout_map_right (c.ι.app i₀) (predColimIso a).inv,
            Category.assoc, ← hMapPred, Under.comp_right, ← Category.assoc,
            Category.assoc (pushout.inl _ _), ← Category.assoc ((Under.pushout _).map _).right,
            ← Under.comp_right, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
            Under.id_right, Category.id_comp]
        rw [Category.assoc, hEqInv]
        exact (DR (L.first a)).attach_eq _
      cellMap_eq a := by
        have hEq : ((L.restrictIso (L.first a)).inv.app (L.firstVertex a)).right ≫
            pushout.inl _ (c.ι.app i₀) ≫ (baseIsoE.hom.app a).right =
            pushout.inl _ (c.ι.app i₀) ≫
              ((DR (L.first a)).baseIso.hom.app (toStage (L.first a) (L.firstVertex a))).right := by
          change ((L.restrictIso (L.first a)).inv.app (L.firstVertex a)).right ≫
              pushout.inl ((restrict L.assemble (glueSubStage stage E (L.first a))).obj
                (L.firstVertex a)).hom (c.ι.app i₀) ≫ (baseIsoE.hom.app a).right = _
          rw [← Category.assoc,
            ← inl_pushout_map_right (c.ι.app i₀) ((L.restrictIso (L.first a)).inv.app (L.firstVertex a)),
            Category.assoc]
          have hApp : (baseIsoE.hom.app a).right =
              ((Under.pushout (c.ι.app i₀)).map ((L.restrictIso (L.first a)).hom.app (L.firstVertex a))).right ≫
              ((DR (L.first a)).baseIso.hom.app (toStage (L.first a) (L.firstVertex a))).right := rfl
          rw [hApp, ← Category.assoc ((Under.pushout _).map _).right,
            ← Under.comp_right, ← Functor.map_comp, Iso.inv_hom_id_app,
            CategoryTheory.Functor.map_id, Under.id_right, Category.id_comp]
          rfl
        rw [Category.assoc, hEq]
        exact (DR (L.first a)).cellMap_eq _ }

/-- Glue a `κ`-small well-ordered coherent family of `DescentStage`s covering a lower set `E ⊆ A`
into a single `DescentStage` on `E` at one common upper bound `i₀ : I`. -/
private noncomputable def glueStages {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {J : Type w} [LinearOrder J] [WellFoundedLT J] (hJ : HasCardinalLT J κ)
    (stage : J → Set A) (hMono : Monotone stage) (hLower : ∀ j, IsLowerSet (stage j))
    {E : Set A} (hE : IsLowerSet E) (hSub : ∀ j, stage j ⊆ E)
    (hCover : ∀ a : E, ∃ j, a.1 ∈ stage j)
    (D : ∀ j, DescentStage F c T (stage j) (hLower j))
    (tr : ∀ {j k : J} (h : j ≤ k), StageTransition F c T (hMono h) (D j) (D k))
    (tr_comp : ∀ {j k l : J} (h₁ : j ≤ k) (h₂ : k ≤ l) (a : stage j),
      (pushoutEqComp (F.map_comp (homOfLE (tr h₁).le) (homOfLE (tr h₂).le)).symm).hom.app
          ((D j).diagram.obj a) ≫
        (Under.pushout (F.map (homOfLE (tr h₂).le))).map ((tr h₁).iso.hom.app a) ≫
        (tr h₂).iso.hom.app ⟨a.1, hMono h₁ a.2⟩ =
      (tr (h₁.trans h₂)).iso.hom.app a) :
    GluedStages F c T hE hSub D tr := by
  let i₀ := glueMaxIdx F c T hJ D
  let hLe := glueLeMax F c T hJ D
  let DR := glueRebase F c T hJ D
  let toStage := glueToStage hSub
  let L := glueLowerDiagram F c T hJ hSub hCover D tr tr_comp
  let baseIsoE := glueBaseIsoE F c T hJ hSub hCover D tr tr_comp
  have hBaseAtStage := glueBaseAtStage F c T hJ hSub hCover D tr tr_comp
  refine
    { glued := glueGluedStage F c T hJ stage hMono hLower hE hSub hCover D tr tr_comp
      toGlued j :=
        { le := hLe j
          iso := NatIso.ofComponents
            (fun a ↦ ((L.restrictIso j).app ((toStage j).symm a)).symm)
            (fun {a b} f ↦ by
              exact ((L.restrictIso j).inv.naturality
                (homOfLE (leOfHom f) : (toStage j).symm a ⟶ (toStage j).symm b)))
          baseIso_compat a := by
            have hBS := hBaseAtStage j ((toStage j).symm a)
            change (pushoutEqComp (c.w (homOfLE (hLe j)))).hom.app ((D j).diagram.obj a) ≫
                (Under.pushout (c.ι.app i₀)).map ((L.restrictIso j).inv.app ((toStage j).symm a)) ≫
                baseIsoE.hom.app ((toStage j).symm a).1 =
              (D j).baseIso.hom.app a
            rw [← hBS, ← Category.assoc ((Under.pushout (c.ι.app i₀)).map _), ← Functor.map_comp,
              Iso.inv_hom_id_app]
            have hMapId : (Under.pushout (c.ι.app i₀)).map
                (𝟙 ((L.diagram j).obj ((toStage j).symm a))) ≫
                (DR j).baseIso.hom.app (toStage j ((toStage j).symm a)) =
                (DR j).baseIso.hom.app (toStage j ((toStage j).symm a)) := by
              rw [CategoryTheory.Functor.map_id, Category.id_comp]
            rw [hMapId]
            change (pushoutEqComp (c.w (homOfLE (hLe j)))).hom.app ((D j).diagram.obj a) ≫
                (pushoutEqComp (c.w (homOfLE (hLe j)))).inv.app ((D j).diagram.obj a) ≫
                (D j).baseIso.hom.app a = (D j).baseIso.hom.app a
            rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] }
      toGlued_comp {j k} h a := by
        have hR : (L.restrictIso j).hom.app ((toStage j).symm a) ≫
            (glueTransE F c T hJ hSub D tr h).hom.app ((toStage j).symm a) =
            (L.restrictIso k).hom.app ((toStage k).symm ⟨a.1, hMono h a.2⟩) :=
          L.restrictIso_hom_app_transition h ((toStage j).symm a)
        have hEq := congrArg (fun m ↦ (L.restrictIso j).inv.app ((toStage j).symm a) ≫ m ≫
          (L.restrictIso k).inv.app ((toStage k).symm ⟨a.1, hMono h a.2⟩)) hR
        rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp,
          Iso.hom_inv_id_app] at hEq
        change _ = (L.restrictIso j).inv.app ((toStage j).symm a) ≫ 𝟙 _ at hEq
        rw [Category.comp_id] at hEq
        rw [← Category.assoc]
        exact hEq }

end GlueStages

omit [WellFoundedLT A] in
private theorem isLowerSet_insert {B : Set A} (hB : IsLowerSet B) {a : A} (hPred : Set.Iio a ⊆ B) :
    IsLowerSet (insert a B) := by
  intro x y hxy hy
  rcases hy with rfl | hy
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (hPred hlt)
  · exact Or.inr (hB hxy hy)

section AdjoinVertex

private def adjoinK (B : Set A) (a : A) : LowerSet B where
  carrier := { b : B | b.1 < a }
  lower' _ _ hle hb := lt_of_le_of_lt hle hb

private def adjoinEK {B : Set A} {a : A} (hPred : Set.Iio a ⊆ B) :
    (adjoinK B a).carrier ≃o Set.Iio a where
  toFun b := ⟨b.1.1, b.2⟩
  invFun b := ⟨⟨b.1, hPred b.2⟩, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def adjoinOrderIso {B : Set A} (hB : IsLowerSet B)
    {a : A} (ha : a ∉ B) :
    (insert a B : Set A) ≃o ExtensionVertex (adjoinK B a) := by
  classical
  exact
    { toFun b := if hb : b.1 ∈ B then .old ⟨b.1, hb⟩ else .new
      invFun
        | .old b => ⟨b.1, Or.inr b.2⟩
        | .new => ⟨a, Or.inl rfl⟩
      left_inv b := by
        by_cases hb : b.1 ∈ B
        · simp [hb]
        · have hEq : b.1 = a := (Set.mem_insert_iff.mp b.2).resolve_right hb
          ext
          simp [hEq, ha]
      right_inv x := by
        cases x with
        | old b => simp [b.2]
        | new => simp [ha]
      map_rel_iff' := by
        intro x y
        by_cases hx : x.1 ∈ B <;> by_cases hy : y.1 ∈ B
        · simp [hx, hy]
        · have hyEq : y.1 = a := (Set.mem_insert_iff.mp y.2).resolve_right hy
          change (if hb : x.1 ∈ B then (ExtensionVertex.old (⟨x.1, hb⟩ : B) : ExtensionVertex (adjoinK B a)) else .new) ≤
              (if hb : y.1 ∈ B then (ExtensionVertex.old (⟨y.1, hb⟩ : B) : ExtensionVertex (adjoinK B a)) else .new) ↔ x.1 ≤ y.1
          rw [dite_eq_left hx, dite_eq_right hy, ExtensionVertex.old_le_new]
          change x.1 < a ↔ x.1 ≤ y.1
          rw [hyEq]
          exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (fun h ↦ ha (h ▸ hx))⟩
        · have hxEq : x.1 = a := (Set.mem_insert_iff.mp x.2).resolve_right hx
          change (if hb : x.1 ∈ B then (ExtensionVertex.old (⟨x.1, hb⟩ : B) : ExtensionVertex (adjoinK B a)) else .new) ≤
              (if hb : y.1 ∈ B then (ExtensionVertex.old (⟨y.1, hb⟩ : B) : ExtensionVertex (adjoinK B a)) else .new) ↔ x.1 ≤ y.1
          rw [dite_eq_right hx, dite_eq_left hy]
          constructor
          · intro hle; exact (ExtensionVertex.not_new_le_old _ hle).elim
          · intro hle
            have hle' : x.1 ≤ y.1 := hle
            rw [hxEq] at hle'
            exact (ha (hB hle' hy)).elim
        · have hxEq : x.1 = a := (Set.mem_insert_iff.mp x.2).resolve_right hx
          have hyEq : y.1 = a := (Set.mem_insert_iff.mp y.2).resolve_right hy
          change (if hb : x.1 ∈ B then (ExtensionVertex.old (⟨x.1, hb⟩ : B) : ExtensionVertex (adjoinK B a)) else .new) ≤
              (if hb : y.1 ∈ B then (ExtensionVertex.old (⟨y.1, hb⟩ : B) : ExtensionVertex (adjoinK B a)) else .new) ↔ x.1 ≤ y.1
          rw [dite_eq_right hx, dite_eq_right hy, hxEq, hyEq]
          simp }

omit [WellFoundedLT A] in
private theorem adjoinOrderIso_of_mem {B : Set A} (hB : IsLowerSet B) {a : A} (ha : a ∉ B)
    (b : (insert a B : Set A)) (hb : b.1 ∈ B) :
    adjoinOrderIso hB ha b = .old ⟨b.1, hb⟩ := by
  classical
  change (if h : b.1 ∈ B then (ExtensionVertex.old (⟨b.1, h⟩ : B) : ExtensionVertex (adjoinK B a)) else .new) =
    .old ⟨b.1, hb⟩
  exact dite_eq_left hb

omit [WellFoundedLT A] in
private theorem adjoinOrderIso_of_not_mem {B : Set A} (hB : IsLowerSet B) {a : A} (ha : a ∉ B)
    (b : (insert a B : Set A)) (hb : b.1 ∉ B) :
    adjoinOrderIso hB ha b = .new := by
  classical
  change (if h : b.1 ∈ B then (ExtensionVertex.old (⟨b.1, h⟩ : B) : ExtensionVertex (adjoinK B a)) else .new) = .new
  exact dite_eq_right hb

private noncomputable def adjoinBaseKIso {B : Set A} {hB : IsLowerSet B}
    (D : DescentStage F c T B hB) {a : A} (hPred : Set.Iio a ⊆ B) :
    (Under.pushout (c.ι.app D.idx)).obj (colimit (restrict D.diagram (adjoinK B a).carrier)) ≅
      colimit (restrict T.diagram (Set.Iio a)) :=
  preservesColimitIso (Under.pushout (c.ι.app D.idx)) (restrict D.diagram (adjoinK B a).carrier) ≪≫
    HasColimit.isoOfEquivalence (adjoinEK hPred).equivalence
      (NatIso.ofComponents (fun (b : (adjoinK B a).carrier) ↦ D.baseIso.app b.1)
        (fun f ↦ D.baseIso.hom.naturality (homOfLE (leOfHom f)))).symm

private theorem adjoinBaseK_ι {B : Set A} {hB : IsLowerSet B}
    (D : DescentStage F c T B hB) {a : A} (hPred : Set.Iio a ⊆ B)
    (b : (adjoinK B a).carrier) :
    (Under.pushout (c.ι.app D.idx)).map (colimit.ι (restrict D.diagram (adjoinK B a).carrier) b) ≫
        (adjoinBaseKIso F c T D hPred).hom =
      D.baseIso.hom.app b.1 ≫ colimit.ι (restrict T.diagram (Set.Iio a)) (adjoinEK hPred b) := by
  dsimp only [adjoinBaseKIso, Iso.trans_hom]
  rw [ι_preservesColimitIso_hom_assoc, HasColimit.ι_isoOfEquivalence_hom]
  rfl

private noncomputable def adjoinBaseKj {B : Set A} {hB : IsLowerSet B}
    (D : DescentStage F c T B hB) {a : A} (hPred : Set.Iio a ⊆ B)
    {j : I} (hij : D.idx ≤ j) :
    (Under.pushout (c.ι.app j)).obj
        (colimit (restrict (D.rebase F c T hij).diagram (adjoinK B a).carrier)) ≅
      colimit (restrict T.diagram (Set.Iio a)) :=
  ((Under.pushout (c.ι.app j)).mapIso
      (preservesColimitIso (Under.pushout (F.map (homOfLE hij)))
        (restrict D.diagram (adjoinK B a).carrier))).symm ≪≫
    ((pushoutEqComp (c.w (homOfLE hij))).app
      (colimit (restrict D.diagram (adjoinK B a).carrier))).symm ≪≫
    adjoinBaseKIso F c T D hPred

private theorem adjoinBaseKj_ι {B : Set A} {hB : IsLowerSet B}
    (D : DescentStage F c T B hB) {a : A} (hPred : Set.Iio a ⊆ B)
    {j : I} (hij : D.idx ≤ j) (b : (adjoinK B a).carrier) :
    (Under.pushout (c.ι.app j)).map
        (colimit.ι (restrict (D.rebase F c T hij).diagram (adjoinK B a).carrier) b) ≫
        (adjoinBaseKj F c T D hPred hij).hom =
      (D.rebase F c T hij).baseIso.hom.app b.1 ≫
        colimit.ι (restrict T.diagram (Set.Iio a)) (adjoinEK hPred b) := by
  let f := F.map (homOfLE hij)
  let colimK_j := preservesColimitIso (Under.pushout f) (restrict D.diagram (adjoinK B a).carrier)
  dsimp only [adjoinBaseKj, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  have hι : (Under.pushout f).map (colimit.ι (restrict D.diagram (adjoinK B a).carrier) b) ≫
      colimK_j.hom = colimit.ι (restrict (D.rebase F c T hij).diagram (adjoinK B a).carrier) b :=
    ι_preservesColimitIso_hom (Under.pushout f) (restrict D.diagram (adjoinK B a).carrier) b
  rw [← hι, Functor.map_comp, Category.assoc, ← Category.assoc ((Under.pushout _).map colimK_j.hom),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hNat := (pushoutEqComp (c.w (homOfLE hij))).inv.naturality
    (colimit.ι (restrict D.diagram (adjoinK B a).carrier) b)
  change ((Under.pushout (c.ι.app j)).map ((Under.pushout f).map _)) ≫
      (pushoutEqComp (c.w (homOfLE hij))).inv.app _ ≫ (adjoinBaseKIso F c T D hPred).hom = _
  rw [← Category.assoc,
    show ((Under.pushout (c.ι.app j)).map ((Under.pushout f).map _)) ≫
      (pushoutEqComp (c.w (homOfLE hij))).inv.app _ =
      (pushoutEqComp (c.w (homOfLE hij))).inv.app _ ≫ (Under.pushout (c.ι.app D.idx)).map _ from hNat,
    Category.assoc, adjoinBaseK_ι F c T D hPred b]
  dsimp only [DescentStage.rebase, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    NatTrans.comp_app]
  simp only [Category.assoc]
  rfl

private theorem adjoinAttPushout {B : Set A} {hB : IsLowerSet B}
    (D : DescentStage F c T B hB) {a : A} (hPred : Set.Iio a ⊆ B)
    {j : I} (hij : D.idx ≤ j)
    (att_j : T.cellSource a ⟶
      ((Under.pushout (F.map (homOfLE hij))).obj (colimit (restrict D.diagram (adjoinK B a).carrier))).right)
    (hAtt_j : att_j ≫
      pushout.inl ((Under.pushout (F.map (homOfLE hij))).obj
        (colimit (restrict D.diagram (adjoinK B a).carrier))).hom (c.ι.app j) ≫
      ((pushoutEqComp (c.w (homOfLE hij))).inv.app
        (colimit (restrict D.diagram (adjoinK B a).carrier))).right =
      T.attach a ≫ (adjoinBaseKIso F c T D hPred).inv.right) :
    (att_j ≫ (preservesColimitIso (Under.pushout (F.map (homOfLE hij)))
        (restrict D.diagram (adjoinK B a).carrier)).hom.right) ≫
      pushout.inl (colimit (restrict (D.rebase F c T hij).diagram (adjoinK B a).carrier)).hom (c.ι.app j) ≫
      (adjoinBaseKj F c T D hPred hij).hom.right = T.attach a := by
  let colimK_j := preservesColimitIso (Under.pushout (F.map (homOfLE hij)))
    (restrict D.diagram (adjoinK B a).carrier)
  dsimp only [adjoinBaseKj, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Under.comp_right]
  change (att_j ≫ colimK_j.hom.right) ≫
      pushout.inl (colimit (restrict D.diagram (adjoinK B a).carrier ⋙
        Under.pushout (F.map (homOfLE hij)))).hom (c.ι.app j) ≫ _ = T.attach a
  rw [Category.assoc, ← Category.assoc colimK_j.hom.right,
    ← inl_pushout_map_right (c.ι.app j) colimK_j.hom, Category.assoc,
    ← Category.assoc ((Under.pushout (c.ι.app j)).map colimK_j.hom).right,
    ← Under.comp_right, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Under.id_right, Category.id_comp]
  have hAtt' : (att_j ≫ pushout.inl ((Under.pushout (F.map (homOfLE hij))).obj
      (colimit (restrict D.diagram (adjoinK B a).carrier))).hom (c.ι.app j) ≫
      ((pushoutEqComp (c.w (homOfLE hij))).inv.app
        (colimit (restrict D.diagram (adjoinK B a).carrier))).right) ≫
      (adjoinBaseKIso F c T D hPred).hom.right = T.attach a := by
    rw [hAtt_j, Category.assoc, ← Under.comp_right, Iso.inv_hom_id, Under.id_right, Category.comp_id]
  change att_j ≫ pushout.inl _ (c.ι.app j) ≫
      ((pushoutEqComp (c.w (homOfLE hij))).inv.app _).right ≫
      (adjoinBaseKIso F c T D hPred).hom.right = T.attach a
  simpa only [Category.assoc] using hAtt'

/-- Build the extended `DescentStage` and `StageTransition` given a factored attaching map `att'` at `j ≥ D.idx`. -/
private def adjoinOldPred {B : Set A} {a : A} (b₀ : B) :
    Set.Iio b₀ ≃o Set.Iio (ExtensionVertex.old (K := adjoinK B a) b₀) where
  toFun z := ⟨ExtensionVertex.old (K := adjoinK B a) z.1,
    (ExtensionVertex.old_lt_old (K := adjoinK B a)).mpr z.2⟩
  invFun
    | ⟨ExtensionVertex.old z, hz⟩ => ⟨z, (ExtensionVertex.old_lt_old (K := adjoinK B a)).mp hz⟩
    | ⟨ExtensionVertex.new, hz⟩ => (ExtensionVertex.not_new_le_old (K := adjoinK B a) b₀ hz.le).elim
  left_inv _ := rfl
  right_inv
    | ⟨ExtensionVertex.old _, _⟩ => rfl
    | ⟨ExtensionVertex.new, hz⟩ => (ExtensionVertex.not_new_le_old (K := adjoinK B a) b₀ hz.le).elim
  map_rel_iff' := Iff.rfl

private noncomputable def adjoinFromFactor {B : Set A} (hB : IsLowerSet B)
    (D : DescentStage F c T B hB) {a : A} (ha : a ∉ B) (hPred : Set.Iio a ⊆ B)
    {j : I} (hij : D.idx ≤ j)
    (att' : T.cellSource a ⟶
      (colimit (restrict (D.rebase F c T hij).diagram (adjoinK B a).carrier)).right)
    (hAttPushout : att' ≫
      pushout.inl (colimit (restrict (D.rebase F c T hij).diagram (adjoinK B a).carrier)).hom (c.ι.app j) ≫
      (adjoinBaseKj F c T D hPred hij).hom.right = T.attach a) :
    PSigma fun D' : DescentStage F c T (insert a B) (isLowerSet_insert hB hPred) ↦
      StageTransition F c T (Set.subset_insert a B) D D' := by
  let B' : Set A := insert a B
  have hB' : IsLowerSet B' := isLowerSet_insert hB hPred
  let K := adjoinK B a
  let Dj := D.rebase F c T hij
  let baseK_j := adjoinBaseKj F c T D hPred hij
  let Gext : ExtensionVertex K ⥤ Under (F.obj j) :=
    extendDiagram K Dj.diagram (f := T.cell a) att'
  let eB' := adjoinOrderIso hB ha
  let G' : B' ⥤ Under (F.obj j) := eB'.monotone.functor ⋙ Gext
  -- Pushout of the new vertex `(Gext.obj .new)` along `c.ι.app j` is canonically isomorphic to `T.diagram.obj a`:
  have hNewPushout :
      IsPushout (T.cell a)
        (att' ≫ pushout.inl (colimit (restrict Dj.diagram K.carrier)).hom (c.ι.app j))
        (pushout.inl (T.cell a) att' ≫ pushout.inl (Gext.obj .new).hom (c.ι.app j))
        ((Under.pushout (c.ι.app j)).map (Under.homMk (pushout.inr (T.cell a) att') :
          colimit (restrict Dj.diagram K.carrier) ⟶ Gext.obj .new)).right := by
    have hRootSq : IsPushout (pushout.inr (T.cell a) att')
        (pushout.inl (colimit (restrict Dj.diagram K.carrier)).hom (c.ι.app j))
        (pushout.inl (Gext.obj .new).hom (c.ι.app j))
        ((Under.pushout (c.ι.app j)).map (Under.homMk (pushout.inr (T.cell a) att') :
          colimit (restrict Dj.diagram K.carrier) ⟶ Gext.obj .new)).right := by
      apply IsPushout.of_left _ (pushout.inl_desc _ _ _).symm (IsPushout.of_hasPushout _ _)
      rw [pushout.inr_desc]
      exact IsPushout.of_hasPushout _ _
    exact (IsPushout.of_hasPushout (T.cell a) att').paste_vert hRootSq
  have sqT : IsPushout (T.cell a)
      (att' ≫ pushout.inl (colimit (restrict Dj.diagram K.carrier)).hom (c.ι.app j))
      (T.cellMap a)
      (baseK_j.hom.right ≫ (latchingMap T.diagram a).right) := by
    refine (T.isPushout a).of_iso (Iso.refl _) (Iso.refl _)
      ((Under.forget c.pt).mapIso baseK_j.symm) (Iso.refl _)
      (by simp)
      (by
        dsimp only [Iso.refl_hom, Functor.mapIso_hom, Iso.symm_hom, Under.forget_map]
        rw [Category.id_comp, ← hAttPushout, Category.assoc, Category.assoc,
          ← Under.comp_right, Iso.hom_inv_id, Under.id_right]
        exact congrArg (att' ≫ ·) (Category.comp_id _))
      (by simp)
      (by
        dsimp only [Iso.refl_hom, Functor.mapIso_hom, Iso.symm_hom, Under.forget_map]
        rw [Category.comp_id, ← Category.assoc, ← Under.comp_right, Iso.inv_hom_id,
          Under.id_right, Category.id_comp])
  let newIsoRight : ((Under.pushout (c.ι.app j)).obj (Gext.obj .new)).right ≅
      (T.diagram.obj a).right :=
    hNewPushout.isoIsPushout _ _ sqT
  have hNewIso_cellMap :
      pushout.inl (T.cell a) att' ≫ pushout.inl (Gext.obj .new).hom (c.ι.app j) ≫
          newIsoRight.hom = T.cellMap a := by
    rw [← Category.assoc]
    exact hNewPushout.inl_isoIsPushout_hom _ _ sqT
  have hNewIso_inr :
      ((Under.pushout (c.ι.app j)).map (Under.homMk (pushout.inr (T.cell a) att') :
          colimit (restrict Dj.diagram K.carrier) ⟶ Gext.obj .new)).right ≫
          newIsoRight.hom =
        baseK_j.hom.right ≫ (latchingMap T.diagram a).right := by
    have h := hNewPushout.inr_isoIsPushout_hom _ _ sqT
    simpa only [Iso.refl_hom, Category.comp_id, Iso.symm_inv, Under.forget_map] using h
  let newIso : (Under.pushout (c.ι.app j)).obj (Gext.obj .new) ≅ T.diagram.obj a :=
    Under.isoMk newIsoRight (by
      rw [← Under.w ((Under.pushout (c.ι.app j)).map
        (Under.homMk (pushout.inr (T.cell a) att') :
          colimit (restrict Dj.diagram K.carrier) ⟶ Gext.obj .new)), Category.assoc, hNewIso_inr]
      exact (Under.w (baseK_j.hom ≫ latchingMap T.diagram a)))
  -- First construct the base-change iso on `ExtensionVertex K` by pattern matching (zero `eqToIso`!):
  let baseIsoExt : Gext ⋙ Under.pushout (c.ι.app j) ≅
      eB'.symm.monotone.functor ⋙ restrict T.diagram B' :=
    NatIso.ofComponents
      (fun
        | .old b => Dj.baseIso.app b
        | .new => newIso)
      (fun {x y} g ↦ by
        have hxy : x ≤ y := leOfHom g
        cases x with
        | old bx =>
          cases y with
          | old by' =>
            exact Dj.baseIso.hom.naturality (homOfLE hxy : bx ⟶ by')
          | new =>
            have hlt : bx.1 < a := ExtensionVertex.old_le_new.mp hxy
            change (Under.pushout (c.ι.app j)).map
                (colimit.ι (restrict Dj.diagram K.carrier) ⟨bx, hlt⟩ ≫
                  Under.homMk (pushout.inr (T.cell a) att')) ≫ newIso.hom =
              Dj.baseIso.hom.app bx ≫ T.diagram.map (homOfLE hlt.le)
            rw [Functor.map_comp, Category.assoc]
            ext
            change ((Under.pushout (c.ι.app j)).map _).right ≫
                ((Under.pushout (c.ι.app j)).map _).right ≫ newIsoRight.hom = _
            rw [hNewIso_inr, ← Category.assoc, ← Under.comp_right,
              adjoinBaseKj_ι F c T D hPred hij ⟨bx, hlt⟩]
            simp only [Under.comp_right, Category.assoc, adjoinEK]
            exact congrArg (fun m ↦ (Dj.baseIso.hom.app bx).right ≫ m)
              (congrArg Under.Hom.right (ι_latchingMap T.diagram a ⟨bx.1, hlt⟩))
        | new =>
          cases y with
          | old _ => exact (ExtensionVertex.not_new_le_old _ hxy).elim
          | new =>
            have hg : g = 𝟙 ExtensionVertex.new := Subsingleton.elim _ _
            subst hg
            rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
              Category.comp_id])
  -- Pull `baseIsoExt` back along `eB' : B' ≃o ExtensionVertex K`:
  let symmApplyIso : eB'.monotone.functor ⋙ eB'.symm.monotone.functor ≅ 𝟭 B' :=
    NatIso.ofComponents (fun b ↦ eqToIso (eB'.symm_apply_apply b))
      (fun {x y} g ↦ Subsingleton.elim _ _)
  let baseIsoB' : G' ⋙ Under.pushout (c.ι.app j) ≅ restrict T.diagram B' :=
    Functor.isoWhiskerLeft eB'.monotone.functor baseIsoExt ≪≫
      Functor.isoWhiskerRight symmApplyIso (restrict T.diagram B')
  have hBaseIsoB'_symm (x : ExtensionVertex K) :
      baseIsoB'.hom.app (eB'.symm x) =
        (Under.pushout (c.ι.app j)).map
            (eqToHom (congrArg Gext.obj (eB'.apply_symm_apply x))) ≫
          baseIsoExt.hom.app x := by
    change baseIsoExt.hom.app (eB' (eB'.symm x)) ≫
        (restrict T.diagram B').map (eqToHom (eB'.symm_apply_apply (eB'.symm x))) =
      (Under.pushout (c.ι.app j)).map
          (eqToHom (congrArg Gext.obj (eB'.apply_symm_apply x))) ≫
        baseIsoExt.hom.app x
    have hNat := baseIsoExt.hom.naturality (eqToHom (eB'.apply_symm_apply x))
    have hMap : (eB'.symm.monotone.functor ⋙ restrict T.diagram B').map
        (eqToHom (eB'.apply_symm_apply x)) =
        (restrict T.diagram B').map (eqToHom (eB'.symm_apply_apply (eB'.symm x))) := by
      change (restrict T.diagram B').map _ = (restrict T.diagram B').map _
      congr 1
    rw [← hMap, ← hNat]
    simp only [Functor.comp_map, eqToHom_map]
  let myOldPred (b₀ : B) :
      Set.Iio b₀ ≃o Set.Iio (ExtensionVertex.old b₀ : ExtensionVertex K) :=
    adjoinOldPred b₀
  let myOldIso (b₀ : B) :
      colimit (restrict Dj.diagram (Set.Iio b₀)) ≅
        colimit (restrict Gext (Set.Iio (.old b₀))) :=
    HasColimit.isoOfEquivalence (myOldPred b₀).equivalence
      (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (fun _ ↦ by exact (Category.comp_id _).trans (Category.id_comp _).symm))
  have hMyOld_ι (b₀ : B) (z : Set.Iio b₀) :
      colimit.ι (restrict Dj.diagram (Set.Iio b₀)) z ≫ (myOldIso b₀).hom =
        colimit.ι (restrict Gext (Set.Iio (.old b₀))) (myOldPred b₀ z) := by
    dsimp only [myOldIso]
    rw [HasColimit.ι_isoOfEquivalence_hom]
    exact Category.id_comp _
  have hMyOld_latch (b₀ : B) :
      (myOldIso b₀).hom ≫ latchingMap Gext (.old b₀) = latchingMap Dj.diagram b₀ := by
    apply colimit.hom_ext
    intro z
    rw [← Category.assoc, hMyOld_ι, ι_latchingMap, ι_latchingMap]
    rfl
  have hExtSup_latch :
      (extensionSupportIso K Dj.diagram (f := T.cell a) att').hom ≫ latchingMap Gext .new =
        Under.homMk (pushout.inr (T.cell a) att') := by
    apply colimit.hom_ext
    intro z
    rw [← Category.assoc, ι_extensionSupportIso_hom, ι_latchingMap]
    rfl
  let extAttach : (x : ExtensionVertex K) →
      T.cellSource (eB'.symm x).1 ⟶ (colimit (restrict Gext (Set.Iio x))).right
    | .old b₀ => Dj.attach b₀ ≫ (myOldIso b₀).hom.right
    | .new => att' ≫ (extensionSupportIso K Dj.diagram (f := T.cell a) att').hom.right
  let extCellMap : (x : ExtensionVertex K) →
      T.cellTarget (eB'.symm x).1 ⟶ (Gext.obj x).right
    | .old b₀ => Dj.cellMap b₀
    | .new => pushout.inl (T.cell a) att'
  have hExtPushout (x : ExtensionVertex K) :
      IsPushout (T.cell (eB'.symm x).1) (extAttach x) (extCellMap x) (latchingMap Gext x).right := by
    cases x with
    | old b₀ =>
      refine (Dj.isPushout b₀).of_iso (Iso.refl _) (Iso.refl _)
        ((Under.forget (F.obj j)).mapIso (myOldIso b₀)) (Iso.refl _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        (by simp [extAttach]) (by simp [extCellMap]) ?_
      simpa only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, Under.forget_map,
        Under.comp_right] using (congrArg Under.Hom.right (hMyOld_latch b₀)).symm
    | new =>
      refine (IsPushout.of_hasPushout (T.cell a) att').of_iso (Iso.refl _) (Iso.refl _)
        ((Under.forget (F.obj j)).mapIso (extensionSupportIso K Dj.diagram (f := T.cell a) att'))
        (Iso.refl _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        (by simp [extAttach]) (by simp [extCellMap]) ?_
      simpa only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, Under.forget_map,
        Under.comp_right, Under.homMk_right] using (congrArg Under.Hom.right hExtSup_latch).symm
  let predReindex (b : B') : Set.Iio b ≃o Set.Iio (eB' b) :=
    { toFun z := ⟨eB' z.1, eB'.strictMono z.2⟩
      invFun z := ⟨eB'.symm z.1, show eB'.symm z.1 < b by
        simpa only [OrderIso.symm_apply_apply] using eB'.symm.strictMono z.2⟩
      left_inv z := Subtype.ext (eB'.symm_apply_apply z.1)
      right_inv z := Subtype.ext (eB'.apply_symm_apply z.1)
      map_rel_iff' := eB'.le_iff_le }
  let predReindexDiag (b : B') :
      restrict G' (Set.Iio b) ≅
        (predReindex b).equivalence.functor ⋙ restrict Gext (Set.Iio (eB' b)) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  let predReindexIso (b : B') :
      colimit (restrict G' (Set.Iio b)) ≅ colimit (restrict Gext (Set.Iio (eB' b))) :=
    HasColimit.isoOfEquivalence (predReindex b).equivalence (predReindexDiag b).symm
  have hPredReindex_ι (b : B') (z : Set.Iio b) :
      colimit.ι (restrict G' (Set.Iio b)) z ≫ (predReindexIso b).hom =
        colimit.ι (restrict Gext (Set.Iio (eB' b))) (predReindex b z) := by
    dsimp only [predReindexIso]
    rw [HasColimit.ι_isoOfEquivalence_hom]
    exact Category.id_comp _
  have hPredReindex_latch (b : B') :
      (predReindexIso b).hom ≫ latchingMap Gext (eB' b) = latchingMap G' b := by
    apply colimit.hom_ext
    intro z
    rw [← Category.assoc, hPredReindex_ι, ι_latchingMap, ι_latchingMap]
    rfl
  have hCellSrc (b : B') : T.cellSource (eB'.symm (eB' b)).1 = T.cellSource b.1 :=
    congrArg (fun u : B' ↦ T.cellSource u.1) (eB'.symm_apply_apply b)
  have hCellTgt (b : B') : T.cellTarget (eB'.symm (eB' b)).1 = T.cellTarget b.1 :=
    congrArg (fun u : B' ↦ T.cellTarget u.1) (eB'.symm_apply_apply b)
  have hCellEq (b : B') :
      T.cell (eB'.symm (eB' b)).1 ≫ eqToHom (hCellTgt b) = eqToHom (hCellSrc b) ≫ T.cell b.1 := by
    have hGen : ∀ (u v : B') (huv : u = v),
        T.cell u.1 ≫ eqToHom (congrArg (fun w : B' ↦ T.cellTarget w.1) huv) =
          eqToHom (congrArg (fun w : B' ↦ T.cellSource w.1) huv) ≫ T.cell v.1 := by
      rintro _ _ rfl; simp
    exact hGen _ _ (eB'.symm_apply_apply b)
  have hAttachExt (x : ExtensionVertex K) :
      (eqToHom (hCellSrc (eB'.symm x)).symm ≫ extAttach (eB' (eB'.symm x)) ≫
          (predReindexIso (eB'.symm x)).inv.right) ≫
        pushout.inl (colimit (restrict G' (Set.Iio (eB'.symm x)))).hom (c.ι.app j) ≫
        (baseChangeLatchingIso F c T hB' baseIsoB' (eB'.symm x)).hom.right =
      T.attach (eB'.symm x).1 := by
    let b := eB'.symm x
    have hxEq : eB' b = x := eB'.apply_symm_apply x
    let predIsoX : colimit (restrict G' (Set.Iio b)) ≅ colimit (restrict Gext (Set.Iio x)) :=
      predReindexIso b ≪≫ eqToIso (by rw [hxEq])
    have hPredX_ι (z : Set.Iio b) :
        colimit.ι (restrict G' (Set.Iio b)) z ≫ predIsoX.hom =
          colimit.ι (restrict Gext (Set.Iio x)) ⟨eB' z.1, hxEq ▸ eB'.strictMono z.2⟩ := by
      dsimp only [predIsoX, Iso.trans_hom]
      rw [← Category.assoc, hPredReindex_ι]
      have hGen : ∀ (y : ExtensionVertex K) (hy : y = x) (w : Set.Iio y),
          colimit.ι (restrict Gext (Set.Iio y)) w ≫ (eqToIso (by rw [hy])).hom =
            colimit.ι (restrict Gext (Set.Iio x)) ⟨w.1, hy ▸ w.2⟩ := by
        rintro _ rfl _; simp
      exact hGen (eB' b) hxEq (predReindex b z)
    have hAttEq : eqToHom (hCellSrc b).symm ≫ extAttach (eB' b) ≫ (predReindexIso b).inv.right =
        extAttach x ≫ predIsoX.inv.right := by
      dsimp only [predIsoX, Iso.trans_inv, Under.comp_right]
      have hGen : ∀ (y : ExtensionVertex K) (hy : y = x)
          (hS : T.cellSource (eB'.symm y).1 = T.cellSource b.1)
          (m : (colimit (restrict Gext (Set.Iio y))).right ⟶
            (colimit (restrict G' (Set.Iio b))).right),
          eqToHom hS.symm ≫ extAttach y ≫ m =
            extAttach x ≫
              (eqToHom (show colimit (restrict Gext (Set.Iio x)) =
                colimit (restrict Gext (Set.Iio y)) by rw [hy])).right ≫ m := by
        rintro _ rfl _ _; simp
      exact hGen (eB' b) hxEq (hCellSrc b) (predReindexIso b).inv.right
    rw [hAttEq]
    cases x with
    | old b₀ =>
      have hOldBase :
          (Under.pushout (c.ι.app j)).map (myOldIso b₀).hom ≫
            (Under.pushout (c.ι.app j)).map predIsoX.inv ≫
            (baseChangeLatchingIso F c T hB' baseIsoB' b).hom =
            (baseChangeLatchingIso F c T hB Dj.baseIso b₀).hom := by
        apply (isColimitOfPreserves (Under.pushout (c.ι.app j))
          (colimit.isColimit (restrict Dj.diagram (Set.Iio b₀)))).hom_ext
        intro z
        change (Under.pushout (c.ι.app j)).map (colimit.ι _ z) ≫
            (Under.pushout (c.ι.app j)).map _ ≫ (Under.pushout (c.ι.app j)).map _ ≫ _ =
          (Under.pushout (c.ι.app j)).map (colimit.ι _ z) ≫ _
        rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp]
        have hStep1 : colimit.ι (restrict Dj.diagram (Set.Iio b₀)) z ≫
            (myOldIso b₀).hom ≫ predIsoX.inv =
            eqToHom (congrArg Gext.obj (eB'.apply_symm_apply (.old z.1)).symm) ≫
              colimit.ι (restrict G' (Set.Iio b)) ⟨eB'.symm (.old z.1), z.2⟩ := by
          rw [← Category.assoc, hMyOld_ι, Iso.comp_inv_eq, Category.assoc, hPredX_ι]
          have hGen : ∀ (y : ExtensionVertex K) (hy : .old z.1 = y) (hyLT : y < .old b₀),
              colimit.ι (restrict Gext (Set.Iio (.old b₀))) (myOldPred b₀ z) =
                eqToHom (congrArg Gext.obj hy) ≫
                  colimit.ι (restrict Gext (Set.Iio (.old b₀))) ⟨y, hyLT⟩ := by
            rintro _ rfl _; exact (Category.id_comp _).symm
          exact hGen _ (eB'.apply_symm_apply (.old z.1)).symm _
        rw [Category.assoc, hStep1, Functor.map_comp, Category.assoc, ι_baseChangeLatchingIso_hom,
          ι_baseChangeLatchingIso_hom, hBaseIsoB'_symm (.old z.1), ← Category.assoc,
          ← Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Functor.map_id, Category.id_comp]
        rfl
      have hComp := congrArg Under.Hom.right hOldBase
      dsimp only [extAttach]
      rw [Category.assoc, Category.assoc, ← Category.assoc _ predIsoX.inv.right,
        ← Under.comp_right (f := (myOldIso b₀).hom) (g := predIsoX.inv),
        ← Category.assoc _ (pushout.inl _ _),
        ← inl_pushout_map_right (c.ι.app j), Category.assoc]
      simp only [Functor.map_comp, Under.comp_right, Category.assoc] at hComp ⊢
      rw [hComp]
      exact Dj.attach_eq b₀
    | new =>
      have hNewBase :
          (Under.pushout (c.ι.app j)).map
              (extensionSupportIso K Dj.diagram (f := T.cell a) att').hom ≫
            (Under.pushout (c.ι.app j)).map predIsoX.inv ≫
            (baseChangeLatchingIso F c T hB' baseIsoB' b).hom =
            baseK_j.hom := by
        apply (isColimitOfPreserves (Under.pushout (c.ι.app j))
          (colimit.isColimit (restrict Dj.diagram K.carrier))).hom_ext
        intro z
        change (Under.pushout (c.ι.app j)).map (colimit.ι _ z) ≫
            (Under.pushout (c.ι.app j)).map _ ≫ (Under.pushout (c.ι.app j)).map _ ≫ _ =
          (Under.pushout (c.ι.app j)).map (colimit.ι _ z) ≫ _
        rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp]
        have hStep1 : colimit.ι (restrict Dj.diagram K.carrier) z ≫
            (extensionSupportIso K Dj.diagram (f := T.cell a) att').hom ≫ predIsoX.inv =
            eqToHom (congrArg Gext.obj (eB'.apply_symm_apply (.old z.1)).symm) ≫
              colimit.ι (restrict G' (Set.Iio b)) ⟨eB'.symm (.old z.1), z.2⟩ := by
          rw [← Category.assoc, ι_extensionSupportIso_hom, Iso.comp_inv_eq, Category.assoc, hPredX_ι]
          have hGen : ∀ (y : ExtensionVertex K) (hy : .old z.1 = y) (hyLT : y < .new),
              colimit.ι (restrict Gext (Set.Iio .new)) (ExtensionVertex.newPredecessors K z) =
                eqToHom (congrArg Gext.obj hy) ≫
                  colimit.ι (restrict Gext (Set.Iio .new)) ⟨y, hyLT⟩ := by
            rintro _ rfl _; simp [ExtensionVertex.newPredecessors]
          exact hGen _ (eB'.apply_symm_apply (.old z.1)).symm _
        rw [Category.assoc, hStep1, Functor.map_comp, Category.assoc, ι_baseChangeLatchingIso_hom,
          adjoinBaseKj_ι F c T D hPred hij z, hBaseIsoB'_symm (.old z.1), ← Category.assoc,
          ← Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Functor.map_id, Category.id_comp]
        rfl
      have hComp := congrArg Under.Hom.right hNewBase
      dsimp only [extAttach]
      rw [Category.assoc, Category.assoc, ← Category.assoc _ predIsoX.inv.right,
        ← Under.comp_right (f := (extensionSupportIso K Dj.diagram (f := T.cell a) att').hom)
          (g := predIsoX.inv),
        ← Category.assoc _ (pushout.inl _ _),
        ← inl_pushout_map_right (c.ι.app j), Category.assoc]
      simp only [Functor.map_comp, Under.comp_right, Category.assoc] at hComp ⊢
      rw [hComp]
      exact hAttPushout
  have hCellMapExt (x : ExtensionVertex K) :
      (eqToHom (hCellTgt (eB'.symm x)).symm ≫ extCellMap (eB' (eB'.symm x))) ≫
        pushout.inl (G'.obj (eB'.symm x)).hom (c.ι.app j) ≫
        (baseIsoB'.hom.app (eB'.symm x)).right =
      T.cellMap (eB'.symm x).1 := by
    rw [hBaseIsoB'_symm x]
    have hGen : ∀ (y : ExtensionVertex K) (hy : y = x)
        (hT : T.cellTarget (eB'.symm y).1 = T.cellTarget (eB'.symm x).1),
        (eqToHom hT.symm ≫ extCellMap y) ≫
          pushout.inl (Gext.obj y).hom (c.ι.app j) ≫
          ((Under.pushout (c.ι.app j)).map (eqToHom (congrArg Gext.obj hy))).right ≫
          (baseIsoExt.hom.app x).right = T.cellMap (eB'.symm x).1 := by
      rintro y hy hT
      subst hy
      cases y with
      | old b₀ =>
        simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Under.id_right, Category.id_comp,
          baseIsoExt, NatIso.ofComponents_hom_app, extCellMap]
        change Dj.cellMap b₀ ≫ pushout.inl (Dj.diagram.obj b₀).hom (c.ι.app j) ≫
            𝟙 _ ≫ (Dj.baseIso.hom.app b₀).right = T.cellMap b₀.1
        rw [Category.id_comp]
        exact Dj.cellMap_eq b₀
      | new =>
        simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Under.id_right, Category.id_comp,
          baseIsoExt, NatIso.ofComponents_hom_app, extCellMap, newIso, Under.isoMk_hom_right]
        change pushout.inl (T.cell a) att' ≫ pushout.inl (Gext.obj .new).hom (c.ι.app j) ≫
            𝟙 _ ≫ newIsoRight.hom = T.cellMap a
        rw [Category.id_comp]
        exact hNewIso_cellMap
    exact hGen (eB' (eB'.symm x)) (eB'.apply_symm_apply x) (hCellTgt (eB'.symm x))
  let D' : DescentStage F c T B' hB' :=
    { idx := j
      diagram := G'
      attach b := eqToHom (hCellSrc b).symm ≫ extAttach (eB' b) ≫ (predReindexIso b).inv.right
      cellMap b := eqToHom (hCellTgt b).symm ≫ extCellMap (eB' b)
      isPushout b := by
        let eSrc := eqToIso (hCellSrc b)
        let eTgt := eqToIso (hCellTgt b)
        let eL := (Under.forget (F.obj j)).mapIso (predReindexIso b).symm
        refine (hExtPushout (eB' b)).of_iso eSrc eTgt eL (Iso.refl _)
          (hCellEq b)
          (by simp [eSrc, eL])
          (by simp [eTgt])
          (by
            have hInv : (predReindexIso b).inv ≫ latchingMap G' b =
                latchingMap Gext (eB' b) := by
              rw [Iso.inv_comp_eq, hPredReindex_latch]
            simpa only [eL, Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, Iso.symm_hom,
              Under.forget_map, Under.comp_right] using (congrArg Under.Hom.right hInv).symm)
      baseIso := baseIsoB'
      attach_eq b := by
        have h := hAttachExt (eB' b)
        rwa [eB'.symm_apply_apply b] at h
      cellMap_eq b := by
        have h := hCellMapExt (eB' b)
        rwa [eB'.symm_apply_apply b] at h }
  refine ⟨D',
    { le := hij
      iso := NatIso.ofComponents
        (fun b ↦ eqToIso (congrArg Gext.obj (eB'.apply_symm_apply (.old b)).symm))
        (fun {b₁ b₂} g ↦ by
          have hGen : ∀ (u v : ExtensionVertex K) (hu : .old b₁ = u) (hv : .old b₂ = v) (huv : u ≤ v),
              Gext.map (homOfLE (show (ExtensionVertex.old b₁ : ExtensionVertex K) ≤ .old b₂ from leOfHom g)) ≫
                eqToHom (congrArg Gext.obj hv) =
              eqToHom (congrArg Gext.obj hu) ≫ Gext.map (homOfLE huv) := by
            rintro _ _ rfl rfl _; simp
          exact hGen _ _ (eB'.apply_symm_apply (.old b₁)).symm (eB'.apply_symm_apply (.old b₂)).symm
            (eB'.monotone (leOfHom g)))
      baseIso_compat b := by
        have hEqB : eB' ⟨b.1, Or.inr b.2⟩ = .old b := eB'.apply_symm_apply (.old b)
        have hBS := hBaseIsoB'_symm (.old b)
        change (pushoutEqComp (c.w (homOfLE hij))).hom.app (D.diagram.obj b) ≫
            (Under.pushout (c.ι.app j)).map (eqToHom (congrArg Gext.obj hEqB.symm)) ≫
            baseIsoB'.hom.app (eB'.symm (.old b)) = D.baseIso.hom.app b
        rw [hBS, ← Category.assoc ((Under.pushout (c.ι.app j)).map _), ← Functor.map_comp,
          eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
        change (pushoutEqComp (c.w (homOfLE hij))).hom.app (D.diagram.obj b) ≫
            ((pushoutEqComp (c.w (homOfLE hij))).inv.app (D.diagram.obj b) ≫ D.baseIso.hom.app b) =
          D.baseIso.hom.app b
        rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] }⟩

/-- Successor step of HTT Lemma A.1.5.11: adjoin one minimal vertex `a ∉ B` (with `Set.Iio a ⊆ B`)
to a `DescentStage` on `B`, moving the compact root forward along `i₀ ≤ j` in `I`. -/
private noncomputable def adjoinVertex {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c)
    {B : Set A} (hB : IsLowerSet B) (D : DescentStage F c T B hB)
    {a : A} (ha : a ∉ B) (hPred : Set.Iio a ⊆ B)
    (hSource : IsCardinalPresentable (T.cellSource a) κ) :
    PSigma fun D' : DescentStage F c T (insert a B) (isLowerSet_insert hB hPred) ↦
      StageTransition F c T (Set.subset_insert a B) D D' := by
  haveI : IsCardinalPresentable (T.cellSource a) κ := hSource
  have hFact := exists_factor_through_pushoutTail (κ := κ) F c hc
    (colimit (restrict D.diagram (adjoinK B a).carrier))
    (T.attach a ≫ (adjoinBaseKIso F c T D hPred).inv.right)
  let j : I := hFact.choose
  have hij : D.idx ≤ j := hFact.choose_spec.choose
  let att_j := hFact.choose_spec.choose_spec.choose
  have hAtt_j := hFact.choose_spec.choose_spec.choose_spec
  let att' := att_j ≫
    (preservesColimitIso (Under.pushout (F.map (homOfLE hij)))
      (restrict D.diagram (adjoinK B a).carrier)).hom.right
  exact adjoinFromFactor F c T hB D ha hPred hij att'
    (adjoinAttPushout F c T D hPred hij att_j hAtt_j)

end AdjoinVertex

/-! ### Section 5: Well-ordered prefixes and transfinite recursion on `WellOrderExtension A` -/

private abbrev WIdx (A : Type w) [PartialOrder A] [WellFoundedLT A] := WellOrderExtension A

private instance {A : Type w} [PartialOrder A] [WellFoundedLT A] : WellFoundedLT (WIdx A) :=
  WellFounded.wellOrderExtension.wellFounded_lt (fun a b : A ↦ a < b)

private abbrev toW {A : Type w} [PartialOrder A] [WellFoundedLT A] : A ≃ WIdx A :=
  toWellOrderExtension

private theorem toW_strictMono {A : Type w} [PartialOrder A] [WellFoundedLT A] :
    StrictMono (toW (A := A)) :=
  toWellOrderExtension_strictMono

private theorem toW_mono {A : Type w} [PartialOrder A] [WellFoundedLT A] :
    Monotone (toW (A := A)) :=
  toW_strictMono.monotone

private def through {A : Type w} [PartialOrder A] [WellFoundedLT A] (i : WIdx A) : Set A :=
  { a : A | toW a ≤ i }

private theorem through_mono {A : Type w} [PartialOrder A] [WellFoundedLT A] :
    Monotone (through (A := A)) :=
  fun _ _ hij _ ha ↦ ha.trans hij

private theorem through_lower {A : Type w} [PartialOrder A] [WellFoundedLT A] (i : WIdx A) :
    IsLowerSet (through i) :=
  fun _ _ hab hb ↦ (toW_mono hab).trans hb

private def strictlyBefore {A : Type w} [PartialOrder A] [WellFoundedLT A] (i : WIdx A) : Set A :=
  { a : A | toW a < i }

private theorem strictlyBefore_lower {A : Type w} [PartialOrder A] [WellFoundedLT A] (i : WIdx A) :
    IsLowerSet (strictlyBefore i) :=
  fun _ _ hab hb ↦ lt_of_le_of_lt (toW_mono hab) hb

private theorem through_eq_insert {A : Type w} [PartialOrder A] [WellFoundedLT A] (i : WIdx A) :
    through i = insert (toW.symm i) (strictlyBefore i) := by
  ext a
  simp only [through, strictlyBefore, Set.mem_ofPred_eq, Set.mem_insert_iff]
  exact le_iff_eq_or_lt.trans (or_congr_left (Equiv.eq_symm_apply toW).symm)

/-- A coherent prefix of `DescentStage`s indexed by a subset `U : Set (WIdx A)`. -/
private structure Prefix (U : Set (WIdx A)) where
  stage (u : U) : DescentStage F c T (through u.1) (through_lower u.1)
  trans {u v : U} (h : u ≤ v) :
    StageTransition F c T (through_mono h) (stage u) (stage v)
  trans_comp {u v z : U} (h₁ : u ≤ v) (h₂ : v ≤ z) (a : through u.1) :
    (pushoutEqComp (F.map_comp (homOfLE (trans h₁).le) (homOfLE (trans h₂).le)).symm).hom.app
        ((stage u).diagram.obj a) ≫
      (Under.pushout (F.map (homOfLE (trans h₂).le))).map ((trans h₁).iso.hom.app a) ≫
      (trans h₂).iso.hom.app ⟨a.1, through_mono h₁ a.2⟩ =
    (trans (h₁.trans h₂)).iso.hom.app a

/-- Literal equality of prefixes on a smaller subset `U₁ ⊆ U₂`. -/
private structure PrefixExtends {U₁ U₂ : Set (WIdx A)}
    (P : Prefix F c T U₁) (Q : Prefix F c T U₂) (h : U₁ ⊆ U₂) : Prop where
  stage_eq (u : U₁) : P.stage u = Q.stage ⟨u.1, h u.2⟩
  trans_eq {u v : U₁} (huv : u ≤ v) :
    HEq (P.trans huv) (Q.trans (show (⟨u.1, h u.2⟩ : U₂) ≤ ⟨v.1, h v.2⟩ from huv))

private theorem PrefixExtends.refl {U : Set (WIdx A)} (P : Prefix F c T U) :
    PrefixExtends F c T P P Set.Subset.rfl :=
  ⟨fun _ ↦ rfl, fun _ ↦ HEq.rfl⟩

private theorem eq_subst_heq {α : Sort*} {a b : α} (h : a = b)
    {P : (x : α) → a = x → Sort*} (x : P a rfl) :
    HEq (@Eq.rec α a P x b h) x := by
  cases h; exact HEq.rfl

/-- Glue a compatible family of prefixes `P : ∀ j : U, Prefix (Set.Iic j.1)` (for a lower set `U`)
into a single `Prefix U`! -/
private noncomputable def gluePrefixes {U : Set (WIdx A)} (_hU : IsLowerSet U)
    (P : ∀ u : U, Prefix F c T (Set.Iic u.1))
    (coh : ∀ {u v : U} (h : u ≤ v),
      PrefixExtends F c T (P u) (P v) (Set.Iic_subset_Iic.mpr h)) :
    Prefix F c T U := by
  let stg (u : U) : DescentStage F c T (through u.1) (through_lower u.1) :=
    (P u).stage ⟨u.1, Set.self_mem_Iic⟩
  have hStgEq {u v : U} (h : u ≤ v) : stg u = (P v).stage ⟨u.1, h⟩ :=
    (coh h).stage_eq ⟨u.1, Set.self_mem_Iic⟩
  let tr {u v : U} (h : u ≤ v) : StageTransition F c T (through_mono h) (stg u) (stg v) :=
    (hStgEq h).symm ▸ (P v).trans (show (⟨u.1, h⟩ : Set.Iic v.1) ≤ ⟨v.1, Set.self_mem_Iic⟩ from h)
  have hTrHEq {u v : U} (h : u ≤ v) :
      HEq (tr h) ((P v).trans (show (⟨u.1, h⟩ : Set.Iic v.1) ≤ ⟨v.1, Set.self_mem_Iic⟩ from h)) := by
    dsimp only [tr]
    exact eq_subst_heq (hStgEq h).symm _
  refine ⟨stg, tr, fun {u v z} h₁ h₂ a ↦ ?_⟩
  have h1 := hStgEq h₁
  have h2 := hStgEq h₂
  have h12 := hStgEq (h₁.trans h₂)
  have hUv := (coh h₂).stage_eq ⟨u.1, h₁⟩
  have hTr1 : HEq (tr h₁) ((P z).trans (show (⟨u.1, h₁.trans h₂⟩ : Set.Iic z.1) ≤ ⟨v.1, h₂⟩ from h₁)) :=
    (hTrHEq h₁).trans ((coh h₂).trans_eq (show (⟨u.1, h₁⟩ : Set.Iic v.1) ≤ ⟨v.1, Set.self_mem_Iic⟩ from h₁))
  have hTr2 : HEq (tr h₂) ((P z).trans (show (⟨v.1, h₂⟩ : Set.Iic z.1) ≤ ⟨z.1, Set.self_mem_Iic⟩ from h₂)) :=
    hTrHEq h₂
  have hTr12 : HEq (tr (h₁.trans h₂)) ((P z).trans (show (⟨u.1, h₁.trans h₂⟩ : Set.Iic z.1) ≤ ⟨z.1, Set.self_mem_Iic⟩ from h₁.trans h₂)) :=
    hTrHEq (h₁.trans h₂)
  -- Transport along the stage equalities to apply `(P z).trans_comp`:
  have hGoal : ∀ (Su : DescentStage F c T (through u.1) (through_lower u.1))
      (Sv : DescentStage F c T (through v.1) (through_lower v.1))
      (t1 : StageTransition F c T (through_mono h₁) Su Sv)
      (t2 : StageTransition F c T (through_mono h₂) Sv (stg z))
      (t12 : StageTransition F c T (through_mono (h₁.trans h₂)) Su (stg z)),
      Su = (P z).stage ⟨u.1, h₁.trans h₂⟩ →
      Sv = (P z).stage ⟨v.1, h₂⟩ →
      HEq t1 ((P z).trans (show (⟨u.1, h₁.trans h₂⟩ : Set.Iic z.1) ≤ ⟨v.1, h₂⟩ from h₁)) →
      HEq t2 ((P z).trans (show (⟨v.1, h₂⟩ : Set.Iic z.1) ≤ ⟨z.1, Set.self_mem_Iic⟩ from h₂)) →
      HEq t12 ((P z).trans (show (⟨u.1, h₁.trans h₂⟩ : Set.Iic z.1) ≤ ⟨z.1, Set.self_mem_Iic⟩ from h₁.trans h₂)) →
      (pushoutEqComp (F.map_comp (homOfLE t1.le) (homOfLE t2.le)).symm).hom.app (Su.diagram.obj a) ≫
        (Under.pushout (F.map (homOfLE t2.le))).map (t1.iso.hom.app a) ≫
        t2.iso.hom.app ⟨a.1, through_mono h₁ a.2⟩ = t12.iso.hom.app a := by
    intro Su Sv t1 t2 t12 hSu hSv ht1 ht2 ht12
    subst hSu hSv
    cases eq_of_heq ht1
    cases eq_of_heq ht2
    cases eq_of_heq ht12
    exact (P z).trans_comp (show (⟨u.1, h₁.trans h₂⟩ : Set.Iic z.1) ≤ ⟨v.1, h₂⟩ from h₁)
      (show (⟨v.1, h₂⟩ : Set.Iic z.1) ≤ ⟨z.1, Set.self_mem_Iic⟩ from h₂) a
  exact hGoal (stg u) (stg v) (tr h₁) (tr h₂) (tr (h₁.trans h₂))
    h12 h2 hTr1 hTr2 hTr12

private theorem gluePrefixes_trans_heq {U : Set (WIdx A)} (_hU : IsLowerSet U)
    (P : ∀ u : U, Prefix F c T (Set.Iic u.1))
    (coh : ∀ {u v : U} (h : u ≤ v),
      PrefixExtends F c T (P u) (P v) (Set.Iic_subset_Iic.mpr h))
    {u v : U} (h : u ≤ v) :
    HEq ((gluePrefixes F c T _hU P coh).trans h)
      ((P v).trans (show (⟨u.1, h⟩ : Set.Iic v.1) ≤ ⟨v.1, Set.self_mem_Iic⟩ from h)) := by
  dsimp only [gluePrefixes]
  exact eq_subst_heq ((coh h).stage_eq ⟨u.1, Set.self_mem_Iic⟩).symm _

private def extendCastStage {E₁ E₂ : Set A} {hE₁ : IsLowerSet E₁} (h : E₁ = E₂)
    (D : DescentStage F c T E₁ hE₁) : DescentStage F c T E₂ (h ▸ hE₁) :=
  match E₂, h with
  | _, rfl => D

private def extendCastTrans {B E₁ E₂ : Set A} {hB : IsLowerSet B} {hE₁ : IsLowerSet E₁}
    (h : E₁ = E₂) {hSub : B ⊆ E₁} {D : DescentStage F c T B hB} {D' : DescentStage F c T E₁ hE₁}
    (t : StageTransition F c T hSub D D') :
    StageTransition F c T (h ▸ hSub) D (extendCastStage F c T h D') :=
  match E₂, h with
  | _, rfl => t

private def extendMkTrans {B E : Set A} {hB : IsLowerSet B} {hE : IsLowerSet E} {hSub : B ⊆ E}
    {D₁ D₁' : DescentStage F c T B hB} {D₂ D₂' : DescentStage F c T E hE}
    (h₁ : D₁ = D₁') (h₂ : D₂ = D₂') (t : StageTransition F c T hSub D₁ D₂) :
    StageTransition F c T hSub D₁' D₂' :=
  match D₁', h₁, D₂', h₂ with
  | _, rfl, _, rfl => t

private noncomputable def extendReflPushoutIso (i₀ : I) :
    Under.pushout (F.map (homOfLE (le_refl i₀))) ≅ 𝟭 (Under (F.obj i₀)) :=
  eqToIso (congrArg (fun g : F.obj i₀ ⟶ F.obj i₀ ↦ Under.pushout g) (F.map_id i₀)) ≪≫
    pushoutIdIso

private theorem extendReflPushoutIso_inl (i₀ : I) (P₀ : Under (F.obj i₀)) :
    pushout.inl P₀.hom (F.map (homOfLE (le_refl i₀))) ≫
        ((extendReflPushoutIso F i₀).hom.app P₀).right =
      𝟙 P₀.right := by
  have hGen : ∀ (f0 : F.obj i₀ ⟶ F.obj i₀) (hf : f0 = 𝟙 (F.obj i₀)),
      pushout.inl P₀.hom f0 ≫
        ((eqToIso (congrArg (fun g : F.obj i₀ ⟶ F.obj i₀ ↦ Under.pushout g) hf) ≪≫
          pushoutIdIso).hom.app P₀).right =
        𝟙 P₀.right := by
    rintro _ rfl
    simpa only [eqToIso_refl, Iso.refl_trans] using inl_pushoutIdIso_hom_right P₀
  exact hGen _ (F.map_id i₀)

private noncomputable def extendReflTrans {E : Set A} {hE : IsLowerSet E}
    (D : DescentStage F c T E hE) :
    StageTransition F c T (Set.Subset.refl E) D D where
  le := le_rfl
  iso := Functor.isoWhiskerLeft D.diagram (extendReflPushoutIso F D.idx)
  baseIso_compat a := by
    dsimp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
    have hId : (pushoutEqComp (c.w (homOfLE (le_refl D.idx)))).hom.app (D.diagram.obj a) ≫
        (Under.pushout (c.ι.app D.idx)).map
          ((extendReflPushoutIso F D.idx).hom.app (D.diagram.obj a)) = 𝟙 _ := by
      apply under_pushout_hom_ext
      change pushout.inl _ (c.ι.app D.idx) ≫
          ((pushoutEqComp _).hom.app _).right ≫ ((Under.pushout _).map _).right =
        pushout.inl _ (c.ι.app D.idx) ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc, inl_pushoutEqComp_hom_right, Category.assoc,
        inl_pushout_map_right, ← Category.assoc, extendReflPushoutIso_inl, Category.id_comp]
    rw [← Category.assoc, hId, Category.id_comp]

private theorem extendIioSmall {κ : Cardinal.{w}} (hA : HasCardinalLT A κ) (i : WIdx A) :
    HasCardinalLT (Set.Iio i) κ := by
  have hW : HasCardinalLT (WIdx A) κ := hA
  exact hW.of_injective Subtype.val Subtype.val_injective

private theorem extendNotMem (i : WIdx A) : toW.symm i ∉ strictlyBefore i := by
  change ¬ toW (toW.symm i) < i
  simp

private theorem extendPredSub (i : WIdx A) : Set.Iio (toW.symm i) ⊆ strictlyBefore i :=
  fun a ha ↦ by
    change toW a < i
    simpa only [Equiv.apply_symm_apply] using toW_strictMono ha

private noncomputable def extendGlued {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hA : HasCardinalLT A κ) (i : WIdx A)
    (P : Prefix F c T (Set.Iio i)) :
    GluedStages F c T
      (strictlyBefore_lower i)
      (fun (j : Set.Iio i) a ha ↦ show toW a < i from lt_of_le_of_lt ha j.2)
      P.stage (fun h ↦ P.trans h) :=
  glueStages F c T (extendIioSmall hA i)
    (fun j : Set.Iio i ↦ through j.1)
    (fun _ _ h ↦ through_mono h)
    (fun j ↦ through_lower j.1)
    (strictlyBefore_lower i)
    (fun (j : Set.Iio i) a ha ↦ show toW a < i from lt_of_le_of_lt ha j.2)
    (fun a ↦ ⟨⟨toW a.1, a.2⟩, show toW a.1 ≤ toW a.1 from le_rfl⟩)
    P.stage (fun h ↦ P.trans h) (fun h₁ h₂ a ↦ P.trans_comp h₁ h₂ a)

section ExtendPrefix

private noncomputable def extendAdjoined {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) :
    PSigma fun D' : DescentStage F c T (insert (toW.symm i) (strictlyBefore i))
        (isLowerSet_insert (strictlyBefore_lower i) (extendPredSub i)) ↦
      StageTransition F c T (Set.subset_insert (toW.symm i) (strictlyBefore i))
        (extendGlued F c T hA i P).glued D' :=
  adjoinVertex F c T hc (strictlyBefore_lower i) (extendGlued F c T hA i P).glued
    (extendNotMem i) (extendPredSub i) hSource

private noncomputable def extendStgNew {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) : DescentStage F c T (through i) (through_lower i) :=
  extendCastStage F c T (through_eq_insert i).symm (extendAdjoined F c T hc hA i hSource P).1

private noncomputable def extendToNewRaw {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) (j : Set.Iio i) :
    StageTransition F c T
      (show through j.1 ⊆ insert (toW.symm i) (strictlyBefore i) from
        fun a ha ↦ Or.inr (show toW a < i from lt_of_le_of_lt ha j.2))
      (P.stage j) (extendAdjoined F c T hc hA i hSource P).1 :=
  let G := extendGlued F c T hA i P
  let S := extendAdjoined F c T hc hA i hSource P
  { le := (G.toGlued j).le.trans S.2.le
    iso :=
      (Functor.isoWhiskerLeft (P.stage j).diagram
        (pushoutEqComp (F.map_comp (homOfLE (G.toGlued j).le) (homOfLE S.2.le)).symm)) ≪≫
      Functor.isoWhiskerRight (G.toGlued j).iso (Under.pushout (F.map (homOfLE S.2.le))) ≪≫
      Functor.isoWhiskerLeft
        (lowerStageInclusion (show through j.1 ⊆ strictlyBefore i from
          fun a ha ↦ show toW a < i from lt_of_le_of_lt ha j.2))
        S.2.iso
    baseIso_compat a := by
      dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
        NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map]
      have hAssoc := pushoutEqComp_assoc
        (F.map_comp (homOfLE (G.toGlued j).le) (homOfLE S.2.le)).symm
        (c.w (homOfLE S.2.le))
        (c.w (homOfLE ((G.toGlued j).le.trans S.2.le)))
        (c.w (homOfLE (G.toGlued j).le)) ((P.stage j).diagram.obj a)
      rw [Functor.map_comp (Under.pushout (c.ι.app S.1.idx)),
        Functor.map_comp (Under.pushout (c.ι.app S.1.idx)), Category.assoc, Category.assoc,
        ← Category.assoc ((pushoutEqComp _).hom.app _), hAssoc]
      have hNat := (pushoutEqComp (c.w (homOfLE S.2.le))).hom.naturality
        ((G.toGlued j).iso.hom.app a)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hNat
      rw [Category.assoc, ← Category.assoc ((pushoutEqComp (c.w (homOfLE S.2.le))).hom.app _),
        ← hNat, Category.assoc]
      have hS2 := S.2.baseIso_compat ((lowerStageInclusion (show through j.1 ⊆ strictlyBefore i from
        fun b hb ↦ show toW b < i from lt_of_le_of_lt hb j.2)).obj a)
      exact (congrArg (fun m ↦ (pushoutEqComp (c.w (homOfLE (G.toGlued j).le))).hom.app
          ((P.stage j).diagram.obj a) ≫
          (Under.pushout (c.ι.app G.glued.idx)).map ((G.toGlued j).iso.hom.app a) ≫ m) hS2).trans
        ((G.toGlued j).baseIso_compat a) }

private noncomputable def extendToNew {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) (j : Set.Iio i) :
    StageTransition F c T (through_mono j.2.le) (P.stage j)
      (extendStgNew F c T hc hA i hSource P) :=
  extendCastTrans F c T (through_eq_insert i).symm (extendToNewRaw F c T hc hA i hSource P j)

private noncomputable def extendStgQ {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) (u : Set.Iic i) :
    DescentStage F c T (through u.1) (through_lower u.1) :=
  if hu : u.1 < i then P.stage ⟨u.1, hu⟩
  else extendCastStage F c T (congrArg through (le_antisymm u.2 (not_lt.mp hu)).symm)
    (extendStgNew F c T hc hA i hSource P)

private theorem extendStgQ_lt {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) (u : Set.Iic i) (hu : u.1 < i) :
    extendStgQ F c T hc hA i hSource P u = P.stage ⟨u.1, hu⟩ := by
  dsimp only [extendStgQ]
  simp only [hu, ↓reduceDIte]

private theorem extendStgQ_not_lt {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) (u : Set.Iic i) (hu : ¬ u.1 < i) :
    extendStgQ F c T hc hA i hSource P u =
      extendCastStage F c T (congrArg through (le_antisymm u.2 (not_lt.mp hu)).symm)
        (extendStgNew F c T hc hA i hSource P) := by
  dsimp only [extendStgQ]
  simp only [hu, ↓reduceDIte]

private noncomputable def extendTrQ {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) {u v : Set.Iic i} (h : u ≤ v) :
    StageTransition F c T (through_mono h)
      (extendStgQ F c T hc hA i hSource P u) (extendStgQ F c T hc hA i hSource P v) :=
  if hv : v.1 < i then
    have hu : u.1 < i := lt_of_le_of_lt h hv
    extendMkTrans F c T (extendStgQ_lt F c T hc hA i hSource P u hu).symm
      (extendStgQ_lt F c T hc hA i hSource P v hv).symm
      (P.trans (show (⟨u.1, hu⟩ : Set.Iio i) ≤ ⟨v.1, hv⟩ from h))
  else
    have hvEq : v.1 = i := le_antisymm v.2 (not_lt.mp hv)
    have hStgV := (extendStgQ_not_lt F c T hc hA i hSource P v hv).symm
    if hu : u.1 < i then
      extendMkTrans F c T (extendStgQ_lt F c T hc hA i hSource P u hu).symm hStgV
        (extendCastTrans F c T (congrArg through hvEq.symm)
          (extendToNew F c T hc hA i hSource P ⟨u.1, hu⟩))
    else
      have huEq : u.1 = i := le_antisymm u.2 (not_lt.mp hu)
      have hStgU := (extendStgQ_not_lt F c T hc hA i hSource P u hu).symm
      have hReflCast : StageTransition F c T (through_mono h)
          (extendCastStage F c T (congrArg through huEq.symm)
            (extendStgNew F c T hc hA i hSource P))
          (extendCastStage F c T (congrArg through hvEq.symm)
            (extendStgNew F c T hc hA i hSource P)) := by
        rcases u with ⟨u, hu'⟩; rcases v with ⟨v, hv'⟩
        dsimp only at huEq hvEq; subst huEq; subst hvEq
        exact extendReflTrans F c T _
      extendMkTrans F c T hStgU hStgV hReflCast

private theorem extendTrQ_lt {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) {u v : Set.Iic i} (h : u ≤ v) (hu : u.1 < i) (hv : v.1 < i) :
    extendTrQ F c T hc hA i hSource P h =
      extendMkTrans F c T (extendStgQ_lt F c T hc hA i hSource P u hu).symm
        (extendStgQ_lt F c T hc hA i hSource P v hv).symm
        (P.trans (show (⟨u.1, hu⟩ : Set.Iio i) ≤ ⟨v.1, hv⟩ from h)) := by
  dsimp only [extendTrQ]
  simp only [hv, ↓reduceDIte]

private theorem extendTrQ_top_lt {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) {u : Set.Iic i} (h : u ≤ ⟨i, Set.mem_Iic.mpr le_rfl⟩)
    (hu : u.1 < i) :
    extendTrQ F c T hc hA i hSource P h =
      extendMkTrans F c T (extendStgQ_lt F c T hc hA i hSource P u hu).symm
        (extendStgQ_not_lt F c T hc hA i hSource P ⟨i, Set.mem_Iic.mpr le_rfl⟩ (lt_irrefl i)).symm
        (extendToNew F c T hc hA i hSource P ⟨u.1, hu⟩) := by
  dsimp only [extendTrQ]
  simp only [lt_irrefl i, hu, ↓reduceDIte]
  rfl

private theorem extendTrQ_top_top {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) :
    extendTrQ F c T hc hA i hSource P (le_refl (⟨i, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic i)) =
      extendMkTrans F c T
        (extendStgQ_not_lt F c T hc hA i hSource P ⟨i, Set.mem_Iic.mpr le_rfl⟩ (lt_irrefl i)).symm
        (extendStgQ_not_lt F c T hc hA i hSource P ⟨i, Set.mem_Iic.mpr le_rfl⟩ (lt_irrefl i)).symm
        (extendReflTrans F c T (extendStgNew F c T hc hA i hSource P)) := by
  dsimp only [extendTrQ]
  simp only [lt_irrefl i, ↓reduceDIte]
  rfl

private theorem stageTransition_comp_triple
    {E₁ E₂ E₃ E₄ : Set A} {h₁ : IsLowerSet E₁} {h₂ : IsLowerSet E₂}
    {h₃ : IsLowerSet E₃} {h₄ : IsLowerSet E₄}
    {hSub₁₂ : E₁ ⊆ E₂} {hSub₂₃ : E₂ ⊆ E₃} {hSub₃₄ : E₃ ⊆ E₄}
    {D₁ : DescentStage F c T E₁ h₁} {D₂ : DescentStage F c T E₂ h₂}
    {D₃ : DescentStage F c T E₃ h₃} {D₄ : DescentStage F c T E₄ h₄}
    (t₁₂ : StageTransition F c T hSub₁₂ D₁ D₂)
    (t₂₃ : StageTransition F c T hSub₂₃ D₂ D₃)
    (t₁₃ : StageTransition F c T (hSub₁₂.trans hSub₂₃) D₁ D₃)
    (t₃₄ : StageTransition F c T hSub₃₄ D₃ D₄)
    (a : E₁)
    (h123 : (pushoutEqComp (F.map_comp (homOfLE t₁₂.le) (homOfLE t₂₃.le)).symm).hom.app
          (D₁.diagram.obj a) ≫
        (Under.pushout (F.map (homOfLE t₂₃.le))).map (t₁₂.iso.hom.app a) ≫
        t₂₃.iso.hom.app ⟨a.1, hSub₁₂ a.2⟩ = t₁₃.iso.hom.app a) :
    (pushoutEqComp (F.map_comp (homOfLE t₁₂.le) (homOfLE (t₂₃.le.trans t₃₄.le))).symm).hom.app
        (D₁.diagram.obj a) ≫
      (Under.pushout (F.map (homOfLE (t₂₃.le.trans t₃₄.le)))).map (t₁₂.iso.hom.app a) ≫
      ((pushoutEqComp (F.map_comp (homOfLE t₂₃.le) (homOfLE t₃₄.le)).symm).hom.app
          (D₂.diagram.obj ⟨a.1, hSub₁₂ a.2⟩) ≫
        (Under.pushout (F.map (homOfLE t₃₄.le))).map (t₂₃.iso.hom.app ⟨a.1, hSub₁₂ a.2⟩) ≫
        t₃₄.iso.hom.app ⟨a.1, hSub₂₃ (hSub₁₂ a.2)⟩) =
    (pushoutEqComp (F.map_comp (homOfLE t₁₃.le) (homOfLE t₃₄.le)).symm).hom.app (D₁.diagram.obj a) ≫
      (Under.pushout (F.map (homOfLE t₃₄.le))).map (t₁₃.iso.hom.app a) ≫
      t₃₄.iso.hom.app ⟨a.1, hSub₂₃ (hSub₁₂ a.2)⟩ := by
  apply under_pushout_hom_ext
  repeat rw [Under.comp_right]
  rw [← Category.assoc, inl_pushoutEqComp_hom_right, Category.assoc,
    ← Category.assoc (pushout.inl ((Under.pushout _).obj _).hom _), inl_pushout_map_right,
    ← Category.assoc, ← Category.assoc, Category.assoc (pushout.inl _ _)]
  dsimp only [Functor.comp_obj, lowerStageInclusion, Monotone.functor_obj, Set.inclusion]
  rw [Category.assoc (t₁₂.iso.hom.app a).right, inl_pushoutEqComp_hom_right]
  simp only [Category.assoc]
  conv_rhs =>
    rw [← Category.assoc, inl_pushoutEqComp_hom_right, Category.assoc,
      ← Category.assoc (pushout.inl ((Under.pushout _).obj _).hom _), inl_pushout_map_right]
  rw [← Category.assoc (pushout.inl ((Under.pushout _).obj _).hom _), inl_pushout_map_right]
  dsimp only [Functor.comp_obj, lowerStageInclusion, Monotone.functor_obj, Set.inclusion]
  have hGInl := congrArg (pushout.inl (D₁.diagram.obj a).hom (F.map (homOfLE t₁₃.le)) ≫ ·)
    (congrArg Under.Hom.right h123)
  rw [Under.comp_right, Under.comp_right, ← Category.assoc, inl_pushoutEqComp_hom_right,
    Category.assoc, ← Category.assoc (pushout.inl ((Under.pushout _).obj _).hom _),
    inl_pushout_map_right] at hGInl
  dsimp only [Functor.comp_obj, lowerStageInclusion, Monotone.functor_obj, Set.inclusion] at hGInl
  simpa only [Category.assoc] using
    congrArg (· ≫ pushout.inl (D₃.diagram.obj ⟨a.1, hSub₂₃ (hSub₁₂ a.2)⟩).hom
      (F.map (homOfLE t₃₄.le)) ≫
      (t₃₄.iso.hom.app ⟨a.1, hSub₂₃ (hSub₁₂ a.2)⟩).right) hGInl

private theorem extendToNew_comp {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) {ju jv : Set.Iio i} (huv : ju ≤ jv) (a : through ju.1) :
    (pushoutEqComp (F.map_comp (homOfLE (P.trans huv).le)
        (homOfLE (extendToNew F c T hc hA i hSource P jv).le)).symm).hom.app
        ((P.stage ju).diagram.obj a) ≫
      (Under.pushout (F.map (homOfLE (extendToNew F c T hc hA i hSource P jv).le))).map
        ((P.trans huv).iso.hom.app a) ≫
      (extendToNew F c T hc hA i hSource P jv).iso.hom.app ⟨a.1, through_mono huv a.2⟩ =
    (extendToNew F c T hc hA i hSource P ju).iso.hom.app a := by
  let G := extendGlued F c T hA i P
  let S := extendAdjoined F c T hc hA i hSource P
  have hRaw : ∀ (E' : Set A) (heq : insert (toW.symm i) (strictlyBefore i) = E'),
      let tU := extendCastTrans F c T heq (extendToNewRaw F c T hc hA i hSource P ju)
      let tV := extendCastTrans F c T heq (extendToNewRaw F c T hc hA i hSource P jv)
      (pushoutEqComp (F.map_comp (homOfLE (P.trans huv).le) (homOfLE tV.le)).symm).hom.app
          ((P.stage ju).diagram.obj a) ≫
        (Under.pushout (F.map (homOfLE tV.le))).map ((P.trans huv).iso.hom.app a) ≫
        tV.iso.hom.app ⟨a.1, through_mono huv a.2⟩ = tU.iso.hom.app a := by
    rintro _ rfl
    exact stageTransition_comp_triple F c T (P.trans huv) (G.toGlued jv) (G.toGlued ju) S.2 a
      (G.toGlued_comp huv a)
  exact hRaw (through i) (through_eq_insert i).symm

private theorem extendTrQ_comp {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) {u v z : Set.Iic i} (h₁ : u ≤ v) (h₂ : v ≤ z)
    (a : through u.1) :
    (pushoutEqComp (F.map_comp
        (homOfLE (extendTrQ F c T hc hA i hSource P h₁).le)
        (homOfLE (extendTrQ F c T hc hA i hSource P h₂).le)).symm).hom.app
        ((extendStgQ F c T hc hA i hSource P u).diagram.obj a) ≫
      (Under.pushout (F.map (homOfLE (extendTrQ F c T hc hA i hSource P h₂).le))).map
        ((extendTrQ F c T hc hA i hSource P h₁).iso.hom.app a) ≫
      (extendTrQ F c T hc hA i hSource P h₂).iso.hom.app ⟨a.1, through_mono h₁ a.2⟩ =
    (extendTrQ F c T hc hA i hSource P (h₁.trans h₂)).iso.hom.app a := by
  by_cases hz : z.1 < i
  · have hv : v.1 < i := lt_of_le_of_lt h₂ hz
    have hu : u.1 < i := lt_of_le_of_lt h₁ hv
    rw [extendTrQ_lt F c T hc hA i hSource P h₁ hu hv,
      extendTrQ_lt F c T hc hA i hSource P h₂ hv hz,
      extendTrQ_lt F c T hc hA i hSource P (h₁.trans h₂) hu hz]
    have hGen : ∀ (Du : DescentStage F c T (through u.1) (through_lower u.1))
        (Dv : DescentStage F c T (through v.1) (through_lower v.1))
        (Dz : DescentStage F c T (through z.1) (through_lower z.1))
        (hU : P.stage ⟨u.1, hu⟩ = Du) (hV : P.stage ⟨v.1, hv⟩ = Dv) (hZ : P.stage ⟨z.1, hz⟩ = Dz),
        let t1 := extendMkTrans F c T hU hV (P.trans (show (⟨u.1, hu⟩ : Set.Iio i) ≤ ⟨v.1, hv⟩ from h₁))
        let t2 := extendMkTrans F c T hV hZ (P.trans (show (⟨v.1, hv⟩ : Set.Iio i) ≤ ⟨z.1, hz⟩ from h₂))
        let t12 := extendMkTrans F c T hU hZ (P.trans (show (⟨u.1, hu⟩ : Set.Iio i) ≤ ⟨z.1, hz⟩ from h₁.trans h₂))
        (pushoutEqComp (F.map_comp (homOfLE t1.le) (homOfLE t2.le)).symm).hom.app (Du.diagram.obj a) ≫
          (Under.pushout (F.map (homOfLE t2.le))).map (t1.iso.hom.app a) ≫
          t2.iso.hom.app ⟨a.1, through_mono h₁ a.2⟩ = t12.iso.hom.app a := by
      rintro _ _ _ rfl rfl rfl
      exact P.trans_comp (show (⟨u.1, hu⟩ : Set.Iio i) ≤ ⟨v.1, hv⟩ from h₁)
        (show (⟨v.1, hv⟩ : Set.Iio i) ≤ ⟨z.1, hz⟩ from h₂) a
    exact hGen _ _ _ (extendStgQ_lt F c T hc hA i hSource P u hu).symm
      (extendStgQ_lt F c T hc hA i hSource P v hv).symm
      (extendStgQ_lt F c T hc hA i hSource P z hz).symm
  · have hzSub : z = ⟨i, Set.mem_Iic.mpr le_rfl⟩ := Subtype.ext (le_antisymm z.2 (not_lt.mp hz))
    subst hzSub
    by_cases hv : v.1 < i
    · have hu : u.1 < i := lt_of_le_of_lt h₁ hv
      rw [extendTrQ_lt F c T hc hA i hSource P h₁ hu hv,
        extendTrQ_top_lt F c T hc hA i hSource P h₂ hv,
        extendTrQ_top_lt F c T hc hA i hSource P (h₁.trans h₂) hu]
      have hGen : ∀ (Du : DescentStage F c T (through u.1) (through_lower u.1))
          (Dv : DescentStage F c T (through v.1) (through_lower v.1))
          (Dz : DescentStage F c T (through i) (through_lower i))
          (hU : P.stage ⟨u.1, hu⟩ = Du) (hV : P.stage ⟨v.1, hv⟩ = Dv)
          (hZ : extendStgNew F c T hc hA i hSource P = Dz),
          let t1 := extendMkTrans F c T hU hV (P.trans (show (⟨u.1, hu⟩ : Set.Iio i) ≤ ⟨v.1, hv⟩ from h₁))
          let t2 := extendMkTrans F c T hV hZ (extendToNew F c T hc hA i hSource P ⟨v.1, hv⟩)
          let t12 := extendMkTrans F c T hU hZ (extendToNew F c T hc hA i hSource P ⟨u.1, hu⟩)
          (pushoutEqComp (F.map_comp (homOfLE t1.le) (homOfLE t2.le)).symm).hom.app (Du.diagram.obj a) ≫
            (Under.pushout (F.map (homOfLE t2.le))).map (t1.iso.hom.app a) ≫
            t2.iso.hom.app ⟨a.1, through_mono h₁ a.2⟩ = t12.iso.hom.app a := by
        rintro _ _ _ rfl rfl rfl
        exact extendToNew_comp F c T hc hA i hSource P
          (show (⟨u.1, hu⟩ : Set.Iio i) ≤ ⟨v.1, hv⟩ from h₁) a
      exact hGen _ _ _ (extendStgQ_lt F c T hc hA i hSource P u hu).symm
        (extendStgQ_lt F c T hc hA i hSource P v hv).symm
        (extendStgQ_not_lt F c T hc hA i hSource P ⟨i, Set.mem_Iic.mpr le_rfl⟩ (lt_irrefl i)).symm
    · have hvSub : v = ⟨i, Set.mem_Iic.mpr le_rfl⟩ := Subtype.ext (le_antisymm v.2 (not_lt.mp hv))
      subst hvSub
      by_cases hu : u.1 < i
      · rw [extendTrQ_top_lt F c T hc hA i hSource P h₁ hu,
          extendTrQ_top_top F c T hc hA i hSource P]
        have hGen : ∀ (Du : DescentStage F c T (through u.1) (through_lower u.1))
            (Di : DescentStage F c T (through i) (through_lower i))
            (hU : P.stage ⟨u.1, hu⟩ = Du) (hI : extendStgNew F c T hc hA i hSource P = Di),
            let t1 := extendMkTrans F c T hU hI (extendToNew F c T hc hA i hSource P ⟨u.1, hu⟩)
            let t2 := extendMkTrans F c T hI hI (extendReflTrans F c T (extendStgNew F c T hc hA i hSource P))
            (pushoutEqComp (F.map_comp (homOfLE t1.le) (homOfLE t2.le)).symm).hom.app (Du.diagram.obj a) ≫
              (Under.pushout (F.map (homOfLE t2.le))).map (t1.iso.hom.app a) ≫
              t2.iso.hom.app ⟨a.1, through_mono h₁ a.2⟩ = t1.iso.hom.app a := by
          rintro _ _ rfl rfl
          dsimp only [extendMkTrans, extendReflTrans, Functor.isoWhiskerLeft_hom,
            Functor.whiskerLeft_app]
          apply under_pushout_hom_ext
          repeat rw [Under.comp_right]
          rw [← Category.assoc, inl_pushoutEqComp_hom_right, Category.assoc,
            ← Category.assoc (pushout.inl ((Under.pushout _).obj _).hom _), inl_pushout_map_right,
            Category.assoc]
          dsimp only [Functor.comp_obj, lowerStageInclusion, Monotone.functor_obj]
          rw [extendReflPushoutIso_inl, Category.comp_id]
          rfl
        exact hGen _ _ (extendStgQ_lt F c T hc hA i hSource P u hu).symm
          (extendStgQ_not_lt F c T hc hA i hSource P ⟨i, Set.mem_Iic.mpr le_rfl⟩ (lt_irrefl i)).symm
      · have huSub : u = ⟨i, Set.mem_Iic.mpr le_rfl⟩ := Subtype.ext (le_antisymm u.2 (not_lt.mp hu))
        subst huSub
        rw [extendTrQ_top_top F c T hc hA i hSource P]
        have hGen : ∀ (Di : DescentStage F c T (through i) (through_lower i))
            (hI : extendStgNew F c T hc hA i hSource P = Di),
            let t := extendMkTrans F c T hI hI (extendReflTrans F c T (extendStgNew F c T hc hA i hSource P))
            (pushoutEqComp (F.map_comp (homOfLE t.le) (homOfLE t.le)).symm).hom.app (Di.diagram.obj a) ≫
              (Under.pushout (F.map (homOfLE t.le))).map (t.iso.hom.app a) ≫
              t.iso.hom.app a = t.iso.hom.app a := by
          rintro _ rfl
          dsimp only [extendMkTrans, extendReflTrans, Functor.isoWhiskerLeft_hom,
            Functor.whiskerLeft_app]
          apply under_pushout_hom_ext
          repeat rw [Under.comp_right]
          rw [← Category.assoc, inl_pushoutEqComp_hom_right, Category.assoc,
            ← Category.assoc (pushout.inl ((Under.pushout _).obj _).hom _), inl_pushout_map_right,
            Category.assoc]
          dsimp only [Functor.comp_obj, lowerStageInclusion, Monotone.functor_obj]
          rw [extendReflPushoutIso_inl, Category.comp_id]
          rfl
        exact hGen _
          (extendStgQ_not_lt F c T hc hA i hSource P ⟨i, Set.mem_Iic.mpr le_rfl⟩ (lt_irrefl i)).symm

/-- Extend a `Prefix (Set.Iio i)` to a `Prefix (Set.Iic i)` preserving all earlier stages and
transitions verbatim. -/
private noncomputable def extendPrefix {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (i : WIdx A) (hSource : IsCardinalPresentable (T.cellSource (toW.symm i)) κ)
    (P : Prefix F c T (Set.Iio i)) :
    { Q : Prefix F c T (Set.Iic i) // PrefixExtends F c T P Q Set.Iio_subset_Iic_self } :=
  ⟨⟨extendStgQ F c T hc hA i hSource P,
    fun h ↦ extendTrQ F c T hc hA i hSource P h,
    fun h₁ h₂ a ↦ extendTrQ_comp F c T hc hA i hSource P h₁ h₂ a⟩,
   ⟨fun u ↦ (extendStgQ_lt F c T hc hA i hSource P ⟨u.1, Set.Iio_subset_Iic_self u.2⟩ u.2).symm,
    fun {u v} huv ↦ by
      have hu : u.1 < i := u.2
      have hv : v.1 < i := v.2
      change HEq (P.trans huv)
        (extendTrQ F c T hc hA i hSource P
          (show (⟨u.1, Set.Iio_subset_Iic_self u.2⟩ : Set.Iic i) ≤
            ⟨v.1, Set.Iio_subset_Iic_self v.2⟩ from huv))
      rw [extendTrQ_lt F c T hc hA i hSource P _ hu hv]
      have hGen : ∀ (Du : DescentStage F c T (through u.1) (through_lower u.1))
          (Dv : DescentStage F c T (through v.1) (through_lower v.1))
          (hU : P.stage u = Du) (hV : P.stage v = Dv),
          HEq (P.trans huv) (extendMkTrans F c T hU hV (P.trans huv)) := by
        rintro _ _ rfl rfl
        exact HEq.rfl
      exact hGen _ _
        (extendStgQ_lt F c T hc hA i hSource P ⟨u.1, Set.Iio_subset_Iic_self u.2⟩ hu).symm
        (extendStgQ_lt F c T hc hA i hSource P ⟨v.1, Set.Iio_subset_Iic_self v.2⟩ hv).symm⟩⟩

end ExtendPrefix

private def ValidPrefixHistory (i : WIdx A)
    (f : ∀ j : Set.Iio i, Option (Prefix F c T (Set.Iic j.1))) : Prop :=
  ∃ P : ∀ j : Set.Iio i, Prefix F c T (Set.Iic j.1),
    (∀ j, f j = some (P j)) ∧
    ∀ {j k : Set.Iio i} (h : j ≤ k),
      PrefixExtends F c T (P j) (P k) (Set.Iic_subset_Iic.mpr h)

private noncomputable def runPrefixStep {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (hSource : ∀ a : A, IsCardinalPresentable (T.cellSource a) κ)
    (i : WIdx A) (f : ∀ j : WIdx A, j < i → Option (Prefix F c T (Set.Iic j))) :
    Option (Prefix F c T (Set.Iic i)) := by
  classical
  exact if h : ValidPrefixHistory F c T i (fun j : Set.Iio i ↦ f j.1 j.2) then
    let P_iio : Prefix F c T (Set.Iio i) :=
      gluePrefixes F c T (IsLowerSet.Iio i) h.choose h.choose_spec.2
    some (extendPrefix F c T hc hA i (hSource (toW.symm i)) P_iio).1
  else none

private noncomputable def runPrefix {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (hSource : ∀ a : A, IsCardinalPresentable (T.cellSource a) κ)
    (i : WIdx A) : Option (Prefix F c T (Set.Iic i)) :=
  wellFounded_lt.fix (runPrefixStep F c T hc hA hSource) i

private theorem runPrefix_eq {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (hSource : ∀ a : A, IsCardinalPresentable (T.cellSource a) κ) (i : WIdx A) :
    runPrefix F c T hc hA hSource i =
      runPrefixStep F c T hc hA hSource i (fun j _ ↦ runPrefix F c T hc hA hSource j) :=
  WellFounded.fix_eq _ _ _

private theorem runPrefix_exists {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (hSource : ∀ a : A, IsCardinalPresentable (T.cellSource a) κ) (i : WIdx A) :
    ∃ P : Prefix F c T (Set.Iic i),
      runPrefix F c T hc hA hSource i = some P ∧
      ∀ j (hj : j < i), ∃ P' : Prefix F c T (Set.Iic j),
        runPrefix F c T hc hA hSource j = some P' ∧
        PrefixExtends F c T P' P (Set.Iic_subset_Iic.mpr hj.le) := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let earlier (j : Set.Iio i) := (ih j.1 j.2).choose
    have he (j : Set.Iio i) : runPrefix F c T hc hA hSource j.1 = some (earlier j) :=
      (ih j.1 j.2).choose_spec.1
    have coh {j k : Set.Iio i} (h : j ≤ k) :
        PrefixExtends F c T (earlier j) (earlier k) (Set.Iic_subset_Iic.mpr h) := by
      rcases lt_or_eq_of_le h with hlt | rfl
      · obtain ⟨P', hP', hExt⟩ := (ih k.1 k.2).choose_spec.2 j.1 hlt
        have eq := Option.some.inj ((he j).symm.trans hP')
        subst P'
        exact hExt
      · exact PrefixExtends.refl F c T _
    have hValid : ValidPrefixHistory F c T i (fun j : Set.Iio i ↦ runPrefix F c T hc hA hSource j.1) :=
      ⟨earlier, he, coh⟩
    let P_iio : Prefix F c T (Set.Iio i) :=
      gluePrefixes F c T (IsLowerSet.Iio i) hValid.choose hValid.choose_spec.2
    let Q := extendPrefix F c T hc hA i (hSource (toW.symm i)) P_iio
    refine ⟨Q.1, ?_, fun j hj ↦ ?_⟩
    · rw [runPrefix_eq]
      unfold runPrefixStep
      rw [dite_eq_left hValid]
    · refine ⟨hValid.choose ⟨j, hj⟩, hValid.choose_spec.1 ⟨j, hj⟩, ?_⟩
      -- Show `PrefixExtends (hValid.choose ⟨j, hj⟩) Q.1`:
      refine ⟨fun u ↦ ?_, fun {u v} huv ↦ ?_⟩
      · have h1 := (hValid.choose_spec.2 (j := ⟨u.1, lt_of_le_of_lt u.2 hj⟩) (k := ⟨j, hj⟩) u.2).stage_eq ⟨u.1, Set.self_mem_Iic⟩
        have h2 := Q.2.stage_eq ⟨u.1, lt_of_le_of_lt u.2 hj⟩
        dsimp only [P_iio, gluePrefixes] at h2
        exact h1.symm.trans h2
      · have h1 := (hValid.choose_spec.2 (j := ⟨v.1, lt_of_le_of_lt v.2 hj⟩) (k := ⟨j, hj⟩) v.2).trans_eq
          (show (⟨u.1, huv⟩ : Set.Iic v.1) ≤ ⟨v.1, Set.self_mem_Iic⟩ from huv)
        have hG : HEq ((hValid.choose ⟨v.1, lt_of_le_of_lt v.2 hj⟩).trans
            (show (⟨u.1, huv⟩ : Set.Iic v.1) ≤ ⟨v.1, Set.self_mem_Iic⟩ from huv))
            (P_iio.trans (show (⟨u.1, lt_of_le_of_lt u.2 hj⟩ : Set.Iio i) ≤ ⟨v.1, lt_of_le_of_lt v.2 hj⟩ from huv)) :=
          (gluePrefixes_trans_heq F c T (IsLowerSet.Iio i) hValid.choose hValid.choose_spec.2
            (u := ⟨u.1, lt_of_le_of_lt u.2 hj⟩) (v := ⟨v.1, lt_of_le_of_lt v.2 hj⟩) huv).symm
        have h2 := Q.2.trans_eq (show (⟨u.1, lt_of_le_of_lt u.2 hj⟩ : Set.Iio i) ≤
          ⟨v.1, lt_of_le_of_lt v.2 hj⟩ from huv)
        exact (h1.symm.trans hG).trans h2

/-- Assemble the global `DescentStage` on `Set.univ : Set A` from a `κ`-filtered poset presentation
of `X`. -/
private noncomputable def finishDescent {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hc : IsColimit c) (hA : HasCardinalLT A κ)
    (hSource : ∀ a : A, IsCardinalPresentable (T.cellSource a) κ) :
    DescentStage F c T (Set.univ : Set A) isLowerSet_univ := by
  let P (i : WIdx A) := (runPrefix_exists F c T hc hA hSource i).choose
  have hEq (i : WIdx A) : runPrefix F c T hc hA hSource i = some (P i) :=
    (runPrefix_exists F c T hc hA hSource i).choose_spec.1
  have coh {i j : WIdx A} (h : i ≤ j) :
      PrefixExtends F c T (P i) (P j) (Set.Iic_subset_Iic.mpr h) := by
    rcases lt_or_eq_of_le h with hlt | rfl
    · obtain ⟨P', hP', hExt⟩ := (runPrefix_exists F c T hc hA hSource j).choose_spec.2 i hlt
      have eq := Option.some.inj ((hEq i).symm.trans hP')
      subst P'
      exact hExt
    · exact PrefixExtends.refl F c T _
  let PAll : Prefix F c T (Set.univ : Set (WIdx A)) :=
    gluePrefixes F c T isLowerSet_univ (fun u ↦ P u.1) (fun h ↦ coh h)
  have hUnivSmall : HasCardinalLT (Set.univ : Set (WIdx A)) κ :=
    hA.of_injective Subtype.val Subtype.val_injective
  let G := glueStages F c T hUnivSmall
    (fun u : (Set.univ : Set (WIdx A)) ↦ through u.1)
    (fun _ _ h ↦ through_mono h)
    (fun u ↦ through_lower u.1)
    isLowerSet_univ
    (fun _ ↦ Set.subset_univ _)
    (fun a ↦ ⟨⟨toW a.1, trivial⟩, show toW a.1 ≤ toW a.1 from le_rfl⟩)
    PAll.stage (fun h ↦ PAll.trans h) (fun h₁ h₂ a ↦ PAll.trans_comp h₁ h₂ a)
  exact G.glued

end TransfiniteDescent

/-! ### Section 6: Main theorem (HTT Lemma A.1.5.11) -/

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma A.1.5.11 (existential form).** In a cocomplete `κ`-accessible category `C`
(in particular, any `κ`-locally presentable category `[IsCardinalLocallyPresentable C κ]`),
every `κ`-small `S`-tree `T : CellTree S X A` whose generating cell sources are `κ`-compact
descends along a map `f : X' ⟶ X` from a `κ`-compact root `X'` to a `CellTree S X' A` (`T'`)
whose base change `T'.baseChange f` is isomorphic to `T` as an `S`-tree under `X`. -/
theorem exists_rootDescent {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C} {X : C}
    (T : CellTree S X A) (hA : HasCardinalLT A κ)
    (hSource : ∀ a : A, IsCardinalPresentable (T.cellSource a) κ) :
    Nonempty (T.RootDescent κ) := by
  -- Present `X` as a `κ`-filtered colimit over a `κ`-directed poset `I` of `κ`-presentable objects:
  obtain ⟨J, _, _, ⟨p⟩⟩ := (isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape X
  obtain ⟨I, _, _, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
  let F : I ⥤ C := e ⋙ p.diag
  let c : Cocone F := p.cocone.whisker e
  let hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv e p.cocone).symm p.isColimit
  have hF (i : I) : IsCardinalPresentable (F.obj i) κ := p.prop_diag_obj (e.obj i)
  -- Run the transfinite descent to obtain a `DescentStage` on `Set.univ : Set A`:
  let D : DescentStage F c T (Set.univ : Set A) isLowerSet_univ :=
    finishDescent F c T hc hA hSource
  -- Reindex `Set.univ : Set A` to `A` via `eUniv : A ≃o (Set.univ : Set A)`:
  let eUniv : A ≃o (Set.univ : Set A) :=
    { toFun a := ⟨a, trivial⟩
      invFun a := a.1
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  let diag' : A ⥤ Under (F.obj D.idx) := eUniv.monotone.functor ⋙ D.diagram
  let predUniv (a : A) : Set.Iio a ≃o Set.Iio (eUniv a) :=
    { toFun b := ⟨eUniv b.1, b.2⟩
      invFun b := ⟨b.1.1, b.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  let predUnivDiag (a : A) :
      restrict diag' (Set.Iio a) ≅
        (predUniv a).equivalence.functor ⋙ restrict D.diagram (Set.Iio (eUniv a)) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  let predUnivIso (a : A) :
      colimit (restrict diag' (Set.Iio a)) ≅ colimit (restrict D.diagram (Set.Iio (eUniv a))) :=
    HasColimit.isoOfEquivalence (predUniv a).equivalence (predUnivDiag a).symm
  have hPredUniv_ι (a : A) (b : Set.Iio a) :
      colimit.ι (restrict diag' (Set.Iio a)) b ≫ (predUnivIso a).hom =
        colimit.ι (restrict D.diagram (Set.Iio (eUniv a))) (predUniv a b) := by
    dsimp only [predUnivIso]
    rw [HasColimit.ι_isoOfEquivalence_hom]
    exact Category.id_comp _
  have hPredUniv_latch (a : A) :
      (predUnivIso a).hom ≫ latchingMap D.diagram (eUniv a) = latchingMap diag' a := by
    apply colimit.hom_ext
    intro b
    rw [← Category.assoc, hPredUniv_ι, ι_latchingMap, ι_latchingMap]
    rfl
  let T' : CellTree S (F.obj D.idx) A :=
    { diagram := diag'
      cellSource := T.cellSource
      cellTarget := T.cellTarget
      cell := T.cell
      cell_mem := T.cell_mem
      attach a := D.attach (eUniv a) ≫ (predUnivIso a).inv.right
      cellMap a := D.cellMap (eUniv a)
      isPushout a := by
        let eL := (Under.forget (F.obj D.idx)).mapIso (predUnivIso a).symm
        refine (D.isPushout (eUniv a)).of_iso (Iso.refl _) (Iso.refl _) eL (Iso.refl _)
          (by simp [eUniv]) (by simp [eL]) (by simp) ?_
        have hInv : (predUnivIso a).inv ≫ latchingMap diag' a = latchingMap D.diagram (eUniv a) := by
          rw [Iso.inv_comp_eq, hPredUniv_latch]
        simpa only [eL, Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, Iso.symm_hom,
          Under.forget_map, Under.comp_right] using (congrArg Under.Hom.right hInv).symm }
  let diagIso : (T'.baseChange (c.ι.app D.idx)).diagram ≅ T.diagram :=
    NatIso.ofComponents (fun a ↦ D.baseIso.app (eUniv a))
      (fun {a b} g ↦ D.baseIso.hom.naturality (homOfLE (leOfHom g) : eUniv a ⟶ eUniv b))
  have hBaseUniv (a : A) :
      (Under.pushout (c.ι.app D.idx)).map (predUnivIso a).inv ≫
          (T'.baseChangeColimitIso (c.ι.app D.idx) (Set.Iio a)).hom ≫
          (HasColimit.isoOfNatIso (Functor.isoWhiskerLeft
            (show Monotone ((↑) : Set.Iio a → A) from fun _ _ h ↦ h).functor diagIso)).hom =
        (baseChangeLatchingIso F c T isLowerSet_univ D.baseIso (eUniv a)).hom := by
    apply (isColimitOfPreserves (Under.pushout (c.ι.app D.idx))
      (colimit.isColimit (restrict D.diagram (Set.Iio (eUniv a))))).hom_ext
    intro b
    change (Under.pushout (c.ι.app D.idx)).map (colimit.ι _ b) ≫
        (Under.pushout (c.ι.app D.idx)).map (predUnivIso a).inv ≫ _ =
      (Under.pushout (c.ι.app D.idx)).map (colimit.ι _ b) ≫ _
    rw [← Category.assoc, ← Functor.map_comp]
    have hι : colimit.ι (restrict D.diagram (Set.Iio (eUniv a))) b ≫ (predUnivIso a).inv =
        colimit.ι (restrict diag' (Set.Iio a)) ((predUniv a).symm b) := by
      rw [Iso.comp_inv_eq]
      exact (hPredUniv_ι a ((predUniv a).symm b)).symm
    rw [hι, ι_baseChangeLatchingIso_hom]
    dsimp only [baseChangeColimitIso]
    rw [ι_preservesColimitIso_hom_assoc, HasColimit.ι_isoOfNatIso_hom]
    rfl
  exact ⟨
    { root := F.obj D.idx
      presentable := hF D.idx
      rootMap := c.ι.app D.idx
      tree := T'
      cellSource_eq _ := rfl
      cellTarget_eq _ := rfl
      cell_eq _ := by simp [T']
      diagramIso := diagIso
      attach_eq a := by
        dsimp only [baseChange, T', eqToHom_refl, Category.id_comp]
        have hComp := congrArg Under.Hom.right (hBaseUniv a)
        rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc (predUnivIso a).inv.right,
          ← Category.assoc (predUnivIso a).inv.right,
          ← inl_pushout_map_right (c.ι.app D.idx) (predUnivIso a).inv]
        simp only [Under.comp_right, Category.assoc] at hComp ⊢
        rw [hComp]
        exact D.attach_eq (eUniv a)
      cellMap_eq a := by
        dsimp only [baseChange, T', diagIso, NatIso.ofComponents_hom_app, eqToHom_refl]
        rw [Category.id_comp, Category.assoc]
        exact D.cellMap_eq (eUniv a) }⟩

/-- **HTT Lemma A.1.5.11.** Choice of a compact-root descent `T.RootDescent κ`. -/
noncomputable def rootDescent {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C} {X : C}
    (T : CellTree S X A) (hA : HasCardinalLT A κ)
    (hSource : ∀ a : A, IsCardinalPresentable (T.cellSource a) κ) :
    T.RootDescent κ :=
  (T.exists_rootDescent hA hSource).some

end HigherToposTheory.CellTree
