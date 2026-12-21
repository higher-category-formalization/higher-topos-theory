module

public import HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion
public import HigherToposTheory.Chapter1.CellTreeTransfiniteRetracts
public import Mathlib.CategoryTheory.Limits.Comma
import HigherToposTheory.Chapter1.FilteredCobaseChange
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Compact weak-equivalence pushouts

The final step of HTT Lemma A.2.6.9 restricts the diagram of pushouts of one
fixed compact arrow. The restricted colimit has the original successor
as a pushout.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HigherToposTheory

open CellTree

noncomputable section

variable {C : Type u} [Category.{v} C]

section PushoutArrows

variable {M N : C} (f : M ⟶ N) [HasPushoutsAlong f]

private def pushoutArrows : Under M ⥤ Arrow C where
  obj X := Arrow.mk (pushout.inl X.hom f)
  map p := Arrow.homMk p.right ((Under.pushout f).map p).right (by simp)
  map_id X := Arrow.hom_ext _ _
    (by simp) (by
      change (((Under.pushout f) ⋙ Under.forget N).map (𝟙 X)) = 𝟙 _
      exact CategoryTheory.Functor.map_id _ _)
  map_comp p q := Arrow.hom_ext _ _
    (by simp) (by
      change (((Under.pushout f) ⋙ Under.forget N).map (p ≫ q)) = _
      exact Functor.map_comp _ _ _)

private def isColimit_pushoutArrows {J : Type*} [Category* J] [IsConnected J]
    {F : J ⥤ Under M} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((pushoutArrows f).mapCocone c) := by
  change IsColimit (C := Comma (𝟭 C) (𝟭 C)) _
  apply Comma.fstSndJointlyReflectColimit
  · exact isColimitOfPreserves (Under.forget M) hc
  · exact isColimitOfPreserves (Under.pushout f ⋙ Under.forget N) hc

private theorem isPushout_pushoutArrows_map {X Y : Under M} (p : X ⟶ Y) :
    IsPushout ((pushoutArrows f).obj X).hom ((pushoutArrows f).map p).left
      ((pushoutArrows f).map p).right ((pushoutArrows f).obj Y).hom := by
  have h₁ := (IsPushout.of_hasPushout X.hom f).flip
  have h₂ := (IsPushout.of_hasPushout Y.hom f).flip
  change IsPushout (pushout.inl X.hom f) p.right ((Under.pushout f).map p).right
    (pushout.inl Y.hom f)
  apply IsPushout.of_top _ ((pushoutArrows f).map p).w.symm h₁
  change IsPushout f (X.hom ≫ p.right)
    (((Under.pushout f).obj X).hom ≫ ((Under.pushout f).map p).right) (pushout.inl Y.hom f)
  rw [Under.w p, Under.w ((Under.pushout f).map p)]
  exact h₂

end PushoutArrows

variable [IsLocallyPresentable.{w} C] {κ τ : Cardinal.{w}} [Fact κ.IsRegular]
  [Fact τ.IsRegular] [IsCardinalAccessibleCategory.{w} C τ]

local instance : HasColimitsOfSize.{w,w} (Arrow C) where
  has_colimits_of_shape _ := Arrow.hasColimitsOfShape

omit [IsCardinalAccessibleCategory C τ] in
private theorem isCardinalPresentable_pushout
    {M N X : C} (f : M ⟶ N) (a : M ⟶ X) [HasPushout a f]
    [IsCardinalPresentable M τ] [IsCardinalPresentable N τ] [IsCardinalPresentable X τ] :
    IsCardinalPresentable (pushout a f) τ := by
  let (i : WalkingSpan) : IsCardinalPresentable ((span a f).obj i) τ :=
    match i with
    | .zero => ‹IsCardinalPresentable M τ›
    | .left => ‹IsCardinalPresentable X τ›
    | .right => ‹IsCardinalPresentable N τ›
  exact isCardinalPresentable_of_isColimit _ (pushout.isColimit a f) τ
    (hasCardinalLT_of_finite _ τ (Fact.out : τ.IsRegular).aleph0_le)

/-- Given the fixed-rank restricted-colimit condition for the arrows in W, an
actual pushout in W of a compact arrow in S is a pushout of a compact
arrow in the intersection. The two legs in the new square land in the given
source and target of the successor. -/
theorem exists_compact_intersection_pushout
    {S W : MorphismProperty C} [S.IsStableUnderCobaseChange] [W.RespectsIso]
    (hW : ContainsSmallFilteredSubcolimits (fun a : Arrow C ↦ W a.hom) κ τ)
    {M N X Y : C} (f : M ⟶ N) (a : M ⟶ X) (b : N ⟶ Y) (g : X ⟶ Y)
    (sq : IsPushout f a b g) (hf : compactArrows S τ f) (hg : W g) :
    ∃ (U V : C) (d : U ⟶ V) (u : U ⟶ X) (v : V ⟶ Y),
      compactArrows (S ⊓ W) τ d ∧ IsPushout d u v g := by
  let : LocallySmall.{w} C := inferInstance
  let : HasFiniteColimits C := hasFiniteColimits_of_hasColimitsOfSize.{w,w} C
  let : IsCardinalPresentable M τ := hf.2.1
  let : IsCardinalPresentable N τ := hf.2.2
  obtain ⟨I, _, _, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C τ).exists_colimitsOfShape X
  obtain ⟨i, a₀, ha₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit τ p.isColimit a
  let : IsFiltered I := isFiltered_of_isCardinalFiltered I τ
  let : IsCardinalFiltered (Under i) τ := inferInstance
  obtain ⟨J, _, _, e, he⟩ := IsCardinalFiltered.exists_cardinal_directed (Under i) τ
  let P := e ⋙ Under.post (X := i) p.diag ⋙ Under.map a₀
  let t := p.cocone.underPost i
  let c := ((Under.map a₀).mapCocone t).whisker e
  let : IsFiltered (Under i) := isFiltered_of_isCardinalFiltered _ τ
  let : IsConnected (Under i) := IsFiltered.isConnected _
  let hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv e _).symm
    (isColimitOfReflects (Under.forget M)
      (isColimitOfPreserves (Under.forget (p.diag.obj i)) (p.isColimit.underPost i)))
  let F := P ⋙ pushoutArrows f
  let d := (pushoutArrows f).mapCocone c
  have hac : c.pt.hom = a := ha₀
  have hsq : IsPushout c.pt.hom f g b := by
    rw [hac]
    exact sq.flip
  let gIso : d.pt ≅ Arrow.mk g :=
    Arrow.isoMk (Iso.refl _) hsq.isoPushout.symm (by
      change 𝟙 _ ≫ g = pushout.inl c.pt.hom f ≫ hsq.isoPushout.inv
      rw [Category.id_comp, hsq.inl_isoPushout_inv])
  let D := d.extend gIso.hom
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  let : IsConnected J := IsFiltered.isConnected J
  let hD : IsColimit D := (isColimit_pushoutArrows f hc).ofIsoColimit
    (Cocone.ext gIso (fun _ ↦ rfl))
  have compact (j : J) : IsCardinalPresentable (F.obj j) τ := by
    let : IsCardinalPresentable ((P.obj j).right) τ := by
      change IsCardinalPresentable (p.diag.obj (e.obj j).right) τ
      exact p.prop_diag_obj (e.obj j).right
    let : IsCardinalPresentable (pushout (P.obj j).hom f) τ :=
      isCardinalPresentable_pushout (τ := τ) f (P.obj j).hom
    change IsCardinalPresentable (Arrow.mk (pushout.inl (P.obj j).hom f)) τ
    exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C)
      (X₁ := (P.obj j).right) (X₂ := pushout (P.obj j).hom f)
      (pushout.inl (P.obj j).hom f)
  obtain ⟨B, _, hB, hBκ, hWB⟩ :=
    hW J F compact D hD hg ∅ (hasCardinalLT_of_finite _ _ (Fact.out : τ.IsRegular).aleph0_le)
  let Q := restrict P B
  let u := colimit.desc Q (c.whisker B.mono_coe.functor)
  let : IsFiltered B := isFiltered_of_isCardinalFiltered B κ
  let : IsConnected B := IsFiltered.isConnected B
  let E := (pushoutArrows f).obj (colimit Q)
  let hE := isColimit_pushoutArrows f (colimit.isColimit Q)
  let eB : colimit (restrict F B) ≅ E := (colimit.isColimit (restrict F B)).coconePointUniqueUpToIso hE
  let q := (pushoutArrows f).map u ≫ gIso.hom
  have hSQ : IsPushout E.hom q.left q.right g := by
    let h := isPushout_pushoutArrows_map f u
    exact h.of_iso (Iso.refl _) (Iso.refl _)
      (Arrow.leftFunc.mapIso gIso) (Arrow.rightFunc.mapIso gIso)
      (by change E.hom ≫ 𝟙 _ = 𝟙 _ ≫ E.hom; rw [Category.comp_id, Category.id_comp])
      (by change _ ≫ gIso.hom.left = 𝟙 _ ≫ (_ ≫ gIso.hom.left); rw [Category.id_comp])
      (by change _ ≫ gIso.hom.right = 𝟙 _ ≫ (_ ≫ gIso.hom.right); rw [Category.id_comp])
      (by change _ ≫ gIso.hom.right = gIso.hom.left ≫ g; exact gIso.hom.w.symm)
  have hEcompact : IsCardinalPresentable E τ := by
    let (b : B) : IsCardinalPresentable ((Q ⋙ pushoutArrows f).obj b) τ := compact b.val
    exact isCardinalPresentable_of_isColimit _ hE τ
      ((hasCardinalLT_arrow_iff_of_isThin _ τ (Fact.out : τ.IsRegular).aleph0_le).2 hB)
  let : IsCardinalPresentable E τ := hEcompact
  have hE_mem : S E.hom := by
    change S (pushout.inl (colimit Q).hom f)
    exact S.of_isPushout (IsPushout.of_hasPushout (colimit Q).hom f) hf.1
  have hIso : W E.hom := (W.arrow_iso_iff eB).1 hWB
  exact ⟨E.left, E.right, E.hom, q.left, q.right,
    ⟨⟨hE_mem, hIso⟩, inferInstance, inferInstance⟩, hSQ⟩

end

end HigherToposTheory
