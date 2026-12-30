module

public import HigherToposTheory.Chapter3.SourceWeakSaturation
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter5.SaturatedOrdinaryNerve

import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Order.Shrink
import Mathlib.SetTheory.Cardinal.Order
import all HigherToposTheory.Chapter5.SaturatedOrdinaryNerve

/-!
# Source-style transfinite composition from undercategory colimits

The support lemma for HTT Remark 5.5.5.4 uses the actual transfinite
clause of [HTT, Definition A.1.2.2 (2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=807),
including the comparison at every stage, not just continuity stages.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

/-- Closure under composition and under colimits of well-founded linear
`Under X`-diagrams whose objects are in `W` imply the source transfinite
composition clause. The colimit hypothesis includes empty diagrams. -/
theorem sourceTransfiniteComposition_of_underColimits (W : MorphismProperty C)
    (hcomp : W.IsStableUnderComposition)
    (hcolim : ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] {X : C}
      (F : J ⥤ Under X) (t : Cocone F), IsColimit t →
      (∀ j, W (F.obj j).hom) → W t.pt.hom) :
    IsStableUnderSourceTransfiniteComposition.{w} W := by
  intro J _ _ X F s hs t ht hstage
  have hall (j : J) : W (F.obj j).hom := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hp : W (s j).pt.hom :=
        hcolim (Set.Iio j) (earlierStages F j) (s j) (hs j) (fun i ↦ ih i.1 i.2)
      have hc := hcomp.comp_mem (s j).pt.hom
        ((hs j).desc ((Set.principalSegIio j).cocone F)).right hp (hstage j)
      exact (Under.w ((hs j).desc ((Set.principalSegIio j).cocone F))) ▸ hc
  exact hcolim J F t ht hall

/-- Send an under-object to its underlying arrow, and a triangle to the
square whose left edge is the identity. -/
def underToArrow (X : C) : Under X ⥤ Arrow C where
  obj f := Arrow.mk f.hom
  map φ := Arrow.homMk (𝟙 X) φ.right (by simp)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

section

variable {J : Type w} [LinearOrder J] [Nonempty J] {X : C}
variable (F : J ⥤ Under X)

omit [Nonempty J] in
/-- All left edges of a cocone on the underlying arrow diagram coincide. -/
theorem underToArrow_cocone_left_eq (s : Cocone (F ⋙ underToArrow X)) (i j : J) :
    (s.ι.app i).left = (s.ι.app j).left := by
  have h (a b : J) (hab : a ≤ b) : (s.ι.app a).left = (s.ι.app b).left := by
    have hn := congrArg Arrow.Hom.left (s.w (homOfLE hab))
    simpa [underToArrow] using hn.symm
  exact (h i (max i j) (le_max_left _ _)).trans (h j (max i j) (le_max_right _ _)).symm

/-- The undercategory test cocone associated to an arrow-category test cocone. -/
noncomputable def underToArrowTestCocone (s : Cocone (F ⋙ underToArrow X)) : Cocone F where
  pt := Under.mk ((s.ι.app (Classical.choice ‹Nonempty J›)).left ≫ s.pt.hom)
  ι :=
    { app := fun j => Under.homMk (s.ι.app j).right (by
        rw [underToArrow_cocone_left_eq F s (Classical.choice ‹Nonempty J›) j]
        exact (Arrow.w (s.ι.app j)).symm)
      naturality := by
        intro i j f
        ext
        have hn := congrArg Arrow.Hom.right (s.w f)
        simpa [underToArrow] using hn }

/-- The canonical under-to-arrow functor carries an actual colimit cocone
of a nonempty linearly ordered diagram to an arrow-category colimit cocone. -/
noncomputable def underToArrowMapCoconeIsColimit (t : Cocone F) (ht : IsColimit t) :
    IsColimit ((underToArrow X).mapCocone t) where
  desc s := Arrow.homMk (s.ι.app (Classical.choice ‹Nonempty J›)).left
    (ht.desc (underToArrowTestCocone F s)).right (by
      change _ = t.pt.hom ≫ (ht.desc (underToArrowTestCocone F s)).right
      exact (Under.w (ht.desc (underToArrowTestCocone F s))).symm)
  fac s j := by
    apply Arrow.hom_ext
    · change (𝟙 X) ≫ (s.ι.app (Classical.choice ‹Nonempty J›)).left = (s.ι.app j).left
      exact (Category.id_comp (show X ⟶ s.pt.left from
        (s.ι.app (Classical.choice ‹Nonempty J›)).left)).trans
          (underToArrow_cocone_left_eq F s _ j)
    · change (t.ι.app j).right ≫ (ht.desc (underToArrowTestCocone F s)).right =
        (s.ι.app j).right
      exact congrArg Under.Hom.right (ht.fac (underToArrowTestCocone F s) j)
  uniq s m hm := by
    have hleft : m.left = (s.ι.app (Classical.choice ‹Nonempty J›)).left := by
      have h := congrArg Arrow.Hom.left (hm (Classical.choice ‹Nonempty J›))
      change (𝟙 X) ≫ m.left = _ at h
      exact (Category.id_comp (show X ⟶ s.pt.left from m.left)).symm.trans h
    apply Arrow.hom_ext m _
    · exact hleft
    · let k : t.pt ⟶ (underToArrowTestCocone F s).pt := Under.homMk m.right (by
        change t.pt.hom ≫ m.right = (s.ι.app (Classical.choice ‹Nonempty J›)).left ≫ s.pt.hom
        have hw := Arrow.w m
        change m.left ≫ s.pt.hom = t.pt.hom ≫ m.right at hw
        rw [← hw, hleft]
        rfl)
      have hk : k = ht.desc (underToArrowTestCocone F s) := ht.uniq _ k (by
        intro j
        apply Under.UnderMorphism.ext
        have h := congrArg Arrow.Hom.right (hm j)
        change (t.ι.app j).right ≫ m.right = (s.ι.app j).right at h
        exact h)
      exact congrArg Under.Hom.right hk

end

section OrdinaryComparison

universe u₁

variable (D : Type u₁) [SmallCategory D]

private abbrev intervalEdge : (ULift.up 0 : ULift.{u₁} (Fin 2)) ⟶ ULift.up 1 :=
  homOfLE (by decide)

/-- Recover an ordinary arrow by evaluating the interval diagram on its unique
nonidentity morphism. -/
private def ordinaryArrowFromDiagram : (ULift.{u₁} (Fin 2) ⥤ D) ⥤ Arrow D where
  obj F := Arrow.mk (F.map intervalEdge)
  map α := Arrow.homMk (α.app (ULift.up 0)) (α.app (ULift.up 1)) (α.naturality _).symm
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- Ordinary arrows and squares present the functor category on the interval,
with `ordinaryArrowDiagram` as the forward functor. -/
@[no_expose] noncomputable def ordinaryArrowDiagramEquivalence : Arrow D ≌ (ULift.{u₁} (Fin 2) ⥤ D) :=
  CategoryTheory.Equivalence.mk (ordinaryArrowDiagram D) (ordinaryArrowFromDiagram D)
    (NatIso.ofComponents (fun f ↦ Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
      change 𝟙 _ ≫ f.hom = f.hom ≫ 𝟙 _
      simp))
      (by
        intro f g s
        apply Arrow.hom_ext
        · change s.left ≫ 𝟙 _ = 𝟙 _ ≫ s.left
          simp
        · change s.right ≫ 𝟙 _ = 𝟙 _ ≫ s.right
          simp))
    (NatIso.ofComponents
      (fun F ↦ NatIso.ofComponents
        (fun k ↦ eqToIso (by rcases k with ⟨i⟩; fin_cases i <;> rfl))
        (by
          rintro ⟨i⟩ ⟨j⟩ f
          fin_cases i <;> fin_cases j
          · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
            simp
          · obtain rfl : f = intervalEdge := Subsingleton.elim _ _
            change F.map intervalEdge ≫ 𝟙 _ = 𝟙 _ ≫ F.map intervalEdge
            simp
          · exact False.elim (by simpa using leOfHom f)
          · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
            simp))
      (by
        intro F G α
        ext ⟨i⟩
        fin_cases i
        · change α.app (ULift.up 0) ≫ 𝟙 _ = 𝟙 _ ≫ α.app (ULift.up 0)
          simp
        · change α.app (ULift.up 1) ≫ 𝟙 _ = 𝟙 _ ≫ α.app (ULift.up 1)
          simp))

end OrdinaryComparison

section OrdinaryClosure

open MonoidalClosed Opposite SSet
open scoped Simplicial

variable {D : Type u} [SmallCategory D] {J : Type u} [LinearOrder J] {X : D}

/-- The actual simplicial cone obtained by mapping the underlying arrow
squares into the interval diagrams and then using the nerve comparison. -/
noncomputable def ordinaryUnderArrowNerveCone {F : J ⥤ Under X} (t : Cocone F) :
    simplicialRightCone (nerve J) ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D) :=
  nerveCoconeDiagram ((ordinaryArrowDiagram D).mapCocone ((underToArrow X).mapCocone t)) ≫
    (ordinaryArrowNerveIso D).hom

/-- For a nonempty linear order, the explicitly compared cone is a colimit
in the simplicial arrow category. -/
theorem isColimitDiagram_ordinaryUnderArrowNerveCone [Nonempty J]
    {F : J ⥤ Under X} (t : Cocone F) (ht : IsColimit t) :
    IsColimitDiagram (ordinaryUnderArrowNerveCone t) := by
  let e := ordinaryArrowDiagramEquivalence D
  have he : IsColimit (e.functor.mapCocone ((underToArrow X).mapCocone t)) :=
    isColimitOfPreserves e.functor (underToArrowMapCoconeIsColimit F t ht)
  have hc := (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨he⟩
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso (ordinaryArrowNerveIso D).hom) _).2 hc

private theorem ordinaryArrowNerveIso_obj_vertex {A B : D} (f : A ⟶ B) :
    (ordinaryArrowNerveIso D).hom.app (op ⦋0⦌)
      (nerveVertex ((ordinaryArrowDiagram D).obj (Arrow.mk f))) =
      arrowVertex (nerveEdge f) := by
  have h := ordinaryArrowNerveComparison_vertex f
  rw [ordinaryArrowNerveComparison, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  rw [show (nerveMap (ordinaryArrowDiagram D)).app (op ⦋0⦌) (nerveVertex (Arrow.mk f)) =
    nerveVertex ((ordinaryArrowDiagram D).obj (Arrow.mk f)) from nerveMap_app_mk₀ _ _] at h
  exact h

/-- On the base, the cone takes each under-object to its literal nerve edge. -/
theorem ordinaryUnderArrowNerveCone_base_vertex {F : J ⥤ Under X} (t : Cocone F) (j : J) :
    (simplicialRightConeDiagram.app (nerve J) ≫ ordinaryUnderArrowNerveCone t).app
      (op ⦋0⦌) (nerveVertex j) = arrowVertex (nerveEdge (F.obj j).hom) := by
  let c := (ordinaryArrowDiagram D).mapCocone ((underToArrow X).mapCocone t)
  change (simplicialJoinInl (nerve J) Δ[0] ≫ nerveCoconeDiagram c ≫
    (ordinaryArrowNerveIso D).hom).app (op ⦋0⦌) (nerveVertex j) = _
  rw [nerveCoconeDiagram_inl_assoc, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [show (nerveMap ((F ⋙ underToArrow X) ⋙ ordinaryArrowDiagram D)).app
      (op ⦋0⦌) (nerveVertex j) = nerveVertex ((ordinaryArrowDiagram D).obj
        (Arrow.mk (F.obj j).hom)) from nerveMap_app_mk₀ _ _]
  exact ordinaryArrowNerveIso_obj_vertex (F.obj j).hom

/-- The apex is the literal nerve edge of the original undercategory cocone point. -/
theorem ordinaryUnderArrowNerveCone_apex_vertex {F : J ⥤ Under X} (t : Cocone F) :
    (ordinaryUnderArrowNerveCone t).app (op ⦋0⦌) (simplicialRightConeVertex (nerve J)) =
      arrowVertex (nerveEdge t.pt.hom) := by
  rw [simplicialRightConeVertex, ← SSet.yonedaEquiv_comp]
  let c := (ordinaryArrowDiagram D).mapCocone ((underToArrow X).mapCocone t)
  change SSet.yonedaEquiv (simplicialJoinInr (nerve J) Δ[0] ≫ nerveCoconeDiagram c ≫
    (ordinaryArrowNerveIso D).hom) = _
  rw [nerveCoconeDiagram_inr_assoc, SSet.yonedaEquiv_comp]
  erw [Equiv.apply_symm_apply]
  exact ordinaryArrowNerveIso_obj_vertex t.pt.hom

/-- Saturation of the simplicial edge class gives closure under the original
undercategory colimits for nonempty linear orders of the permitted size. -/
theorem IsSaturated.ordinaryNerveMorphismProperty_mem_of_underColimit
    {S : Set ((Δ[1] : SSet.{u}) ⟶ nerve D)} (hS : IsSaturated.{u, w} S)
    [Nonempty J] (hJ : FunctorToTypes.Small.{w} (nerve J))
    {F : J ⥤ Under X} (t : Cocone F) (ht : IsColimit t)
    (hF : ∀ j, ordinaryNerveMorphismProperty S (F.obj j).hom) :
    ordinaryNerveMorphismProperty S t.pt.hom := by
  have h := hS.colimit hJ (isColimitDiagram_ordinaryUnderArrowNerveCone t ht) (by
    intro z
    obtain ⟨j, rfl⟩ := (nerveEquiv.symm : J ≃ (nerve J) _⦋0⦌).surjective z
    change edgeOfArrowVertex ((simplicialRightConeDiagram.app (nerve J) ≫
      ordinaryUnderArrowNerveCone t).app (op ⦋0⦌) (nerveVertex j)) ∈ S
    rw [ordinaryUnderArrowNerveCone_base_vertex, edgeOfArrowVertex_arrowVertex]
    exact hF j)
  rw [ordinaryUnderArrowNerveCone_apex_vertex, edgeOfArrowVertex_arrowVertex] at h
  exact h

/-- The original ordinary composable pair gives the triangle used in saturation. -/
theorem IsSaturated.ordinaryNerveMorphismProperty_isStableUnderComposition
    {S : Set ((Δ[1] : SSet.{u}) ⟶ nerve D)} (hS : IsSaturated.{u, w} S) :
    (ordinaryNerveMorphismProperty S).IsStableUnderComposition where
  comp_mem f g hf hg := by
    change nerveEdge (f ≫ g) ∈ S
    have h := hS.comp (NerveSimplices.triangle f g)
    rw [NerveSimplices.triangle_face01, NerveSimplices.triangle_face12,
      NerveSimplices.triangle_face02] at h
    exact h hf hg

private theorem isEquivalenceEdge_nerveEdge_of_isIso {A B : D} (f : A ⟶ B) [IsIso f] :
    IsEquivalenceEdge (nerveEdge f) := by
  classical
  have hm : SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f :=
    Equiv.apply_symm_apply _ _
  unfold IsEquivalenceEdge
  rw [hm]
  suffices hi : IsIso (SSet.HomotopyCategory.homMk (nerve.edgeMk f)) by
    have same {a b a' b' : (nerve D) _⦋0⦌}
        (e : (nerve D).Edge a b) (e' : (nerve D).Edge a' b') (h : e.edge = e'.edge) :
        IsIso (SSet.HomotopyCategory.homMk e) → IsIso (SSet.HomotopyCategory.homMk e') := by
      have hs := e.src_eq.symm.trans ((congrArg ((nerve D).δ 1) h).trans e'.src_eq)
      have ht := e.tgt_eq.symm.trans ((congrArg ((nerve D).δ 0) h).trans e'.tgt_eq)
      cases hs
      cases ht
      cases SSet.Edge.ext h
      exact id
    exact same (nerve.edgeMk f) _ rfl hi
  refine ⟨⟨SSet.HomotopyCategory.homMk (nerve.edgeMk (inv f)), ?_, ?_⟩⟩
  · rw [SSet.HomotopyCategory.homMk_comp_homMk (Classical.choice
      ((nerve.nonempty_compStruct_iff f (inv f) (𝟙 A)).2 (IsIso.hom_inv_id f))),
      nerve.edgeMk_id]
    exact SSet.HomotopyCategory.homMk_id (nerveVertex A)
  · rw [SSet.HomotopyCategory.homMk_comp_homMk (Classical.choice
      ((nerve.nonempty_compStruct_iff (inv f) f (𝟙 B)).2 (IsIso.inv_hom_id f))),
      nerve.edgeMk_id]
    exact SSet.HomotopyCategory.homMk_id (nerveVertex B)

private theorem ordinaryNerveMorphismProperty_mem_of_empty_underColimit
    {S : Set ((Δ[1] : SSet.{u}) ⟶ nerve D)} (hS : IsSaturated.{u, w} S)
    {K : Type v} [Category.{w} K] [IsEmpty K]
    {F : K ⥤ Under X} (t : Cocone F) (ht : IsColimit t) :
    ordinaryNerveMorphismProperty S t.pt.hom := by
  let test (Y : Under X) : Cocone F :=
    { pt := Y
      ι.app j := isEmptyElim j
      ι.naturality {j} := isEmptyElim j }
  let hinit : IsInitial t.pt := IsInitial.ofUniqueHom (fun Y ↦ ht.desc (test Y))
    (fun Y m ↦ ht.uniq (test Y) m (fun j ↦ isEmptyElim j))
  let e := Under.mkIdInitial.uniqueUpToIso hinit
  have he : e.hom.right = t.pt.hom := by simpa using Under.w e.hom
  have : IsIso t.pt.hom := by
    rw [← he]
    exact ((Under.forget X).mapIso e).isIso_hom
  exact hS.equivalence (isEquivalenceEdge_nerveEdge_of_isIso t.pt.hom)

private theorem small_nerve_linearOrder {K : Type u} [LinearOrder K] [Small.{w} K] :
    FunctorToTypes.Small.{w} (nerve K) := by
  intro d
  change Small.{w} (ComposableArrows K d.unop.len)
  exact small_of_injective (f := fun F ↦ F.obj) (fun _ _ h ↦ nerve.ext_of_isThin h)

private theorem small_of_not_small (K : Type w) (hK : ¬ Small.{u} K) (A : Type u) :
    Small.{w} A := by
  rcases le_total (Cardinal.lift.{w} (Cardinal.mk A)) (Cardinal.lift.{u} (Cardinal.mk K)) with h | h
  · obtain ⟨f⟩ := Cardinal.lift_mk_le'.1 h
    exact small_of_injective f.injective
  · obtain ⟨f⟩ := Cardinal.lift_mk_le'.1 h
    exact (hK (small_of_injective f.injective)).elim

section CoconeImage

variable {A : Type u} [SmallCategory A] {K : Type v} [Category.{w} K] {G : K ⥤ A}

-- Use the legs as objects, not just their domains: two equal domains can
-- carry different legs of the original cocone.
private abbrev coconeLegs (c : Cocone G) : ObjectProperty (Over c.pt) :=
  fun a ↦ ∃ j, (Over.lift G c.ι).obj j = a

private def coconeLegsLift (c : Cocone G) : K ⥤ (coconeLegs c).FullSubcategory :=
  (coconeLegs c).lift (Over.lift G c.ι) (fun j ↦ ⟨j, rfl⟩)

private def coconeOfLegs (c : Cocone G) : Cocone ((coconeLegs c).ι ⋙ Over.forget c.pt) where
  pt := c.pt
  ι.app a := a.obj.hom
  ι.naturality _ _ f := (Over.w f.hom).trans (Category.comp_id _).symm

-- Whiskering a test cocone back to G gives its unique descent. Every leg
-- of the new diagram has a representative in G, so the original
-- factorization and uniqueness equations suffice.
private def isColimitCoconeOfLegs (c : Cocone G) (hc : IsColimit c) :
    IsColimit (coconeOfLegs c) where
  desc s := hc.desc (s.whisker (coconeLegsLift c))
  fac s a := by
    obtain ⟨a, j, rfl⟩ := a
    exact hc.fac (s.whisker (coconeLegsLift c)) j
  uniq s m hm := hc.uniq (s.whisker (coconeLegsLift c)) m
    (fun j ↦ hm ((coconeLegsLift c).obj j))

end CoconeImage

-- For K too large for the ambient nerve, present the same colimit on the
-- full subcategory of the overcategory spanned by its legs. This new nerve
-- is in the ambient universe, and is pointwise w-small by cardinal comparison.
private theorem ordinaryNerveMorphismProperty_mem_of_large_underColimit
    {S : Set ((Δ[1] : SSet.{u}) ⟶ nerve D)} (hS : IsSaturated.{u, w} S)
    {K : Type w} [LinearOrder K] [Nonempty K] (hK : ¬ Small.{u} K)
    {F : K ⥤ Under X} (t : Cocone F) (ht : IsColimit t)
    (hF : ∀ j, ordinaryNerveMorphismProperty S (F.obj j).hom) :
    ordinaryNerveMorphismProperty S t.pt.hom := by
  let c := (underToArrow X).mapCocone t
  let a := coconeOfLegs c
  let L := (coconeLegs c).FullSubcategory
  let G : L ⥤ (ULift.{u} (Fin 2) ⥤ D) :=
    ((coconeLegs c).ι ⋙ Over.forget c.pt) ⋙ ordinaryArrowDiagram D
  let b : Cocone G := (ordinaryArrowDiagram D).mapCocone a
  let q : simplicialRightCone (nerve L) ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D) :=
    nerveCoconeDiagram b ≫ (ordinaryArrowNerveIso D).hom
  have hc : IsColimit a := isColimitCoconeOfLegs c (underToArrowMapCoconeIsColimit F t ht)
  have hb : IsColimit b := isColimitOfPreserves (ordinaryArrowDiagramEquivalence D).functor hc
  have hq : IsColimitDiagram q := (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso (ordinaryArrowNerveIso D).hom) _).2
    ((isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨hb⟩)
  have h := hS.colimit (fun d ↦ small_of_not_small K hK ((nerve L).obj d)) hq (by
    intro z
    obtain ⟨⟨_, j, rfl⟩, rfl⟩ := (nerveEquiv.symm : L ≃ (nerve L) _⦋0⦌).surjective z
    let l : L := (coconeLegsLift c).obj j
    have hbase : simplicialJoinInl (nerve L) Δ[0] ≫ nerveCoconeDiagram b ≫
        (ordinaryArrowNerveIso D).hom = nerveMap G ≫ (ordinaryArrowNerveIso D).hom :=
      nerveCoconeDiagram_inl_assoc b _
    change edgeOfArrowVertex ((simplicialJoinInl (nerve L) Δ[0] ≫ nerveCoconeDiagram b ≫
      (ordinaryArrowNerveIso D).hom).app (op ⦋0⦌) (nerveVertex l)) ∈ S
    rw [hbase, NatTrans.comp_app, ConcreteCategory.comp_apply]
    have hl : (nerveMap G).app (op ⦋0⦌) (nerveVertex l) =
        nerveVertex ((ordinaryArrowDiagram D).obj (Arrow.mk (F.obj j).hom)) :=
      nerveMap_app_mk₀ G l
    rw [hl, ordinaryArrowNerveIso_obj_vertex (F.obj j).hom, edgeOfArrowVertex_arrowVertex]
    exact hF j)
  have hapex : q.app (op ⦋0⦌) (simplicialRightConeVertex (nerve L)) =
      arrowVertex (nerveEdge t.pt.hom) := by
    rw [simplicialRightConeVertex, ← SSet.yonedaEquiv_comp]
    have hr : simplicialJoinInr (nerve L) Δ[0] ≫ nerveCoconeDiagram b ≫
        (ordinaryArrowNerveIso D).hom =
        SSet.yonedaEquiv.symm (nerveVertex b.pt) ≫ (ordinaryArrowNerveIso D).hom :=
      nerveCoconeDiagram_inr_assoc b _
    change SSet.yonedaEquiv (simplicialJoinInr (nerve L) Δ[0] ≫
      nerveCoconeDiagram b ≫ (ordinaryArrowNerveIso D).hom) = _
    rw [hr, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ordinaryArrowNerveIso_obj_vertex t.pt.hom
  rw [hapex, edgeOfArrowVertex_arrowVertex] at h
  exact h

/-- **HTT Remark 5.5.5.4 (transfinite clause).** Saturation of the edge class
implies closure of its ordinary morphisms under source transfinite composition.
The ordinal universe `w` is independent of the ambient nerve universe `u`. -/
theorem IsSaturated.ordinaryNerveMorphismProperty_isStableUnderSourceTransfiniteComposition
    {S : Set ((Δ[1] : SSet.{u}) ⟶ nerve D)} (hS : IsSaturated.{u, w} S) :
    IsStableUnderSourceTransfiniteComposition.{w} (ordinaryNerveMorphismProperty S) := by
  classical
  refine sourceTransfiniteComposition_of_underColimits _
    hS.ordinaryNerveMorphismProperty_isStableUnderComposition ?_
  intro K _ _ X F t ht hF
  cases isEmpty_or_nonempty K with
  | inl hempty =>
      let := hempty
      exact ordinaryNerveMorphismProperty_mem_of_empty_underColimit hS t ht
  | inr hne =>
      let := hne
      by_cases hK : Small.{u} K
      · let e : Shrink.{u} K ≃o K := (orderIsoShrink K).symm
        let : Small.{w} (Shrink.{u} K) := small_of_injective e.injective
        let : Nonempty (Shrink.{u} K) := hne.map e.symm
        exact hS.ordinaryNerveMorphismProperty_mem_of_underColimit small_nerve_linearOrder
          (t.whisker e.equivalence.functor) (ht.whiskerEquivalence e.equivalence)
          (fun j ↦ hF (e j))
      · exact ordinaryNerveMorphismProperty_mem_of_large_underColimit hS hK t ht hF

end OrdinaryClosure

end HigherToposTheory
