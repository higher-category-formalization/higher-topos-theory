module

public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability

import HigherToposTheory.Chapter1.DiagramWeakSaturation
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda

/-!
# Source ranks for shared-core enlargements

An original-small filtered diagram in the enlarged category can be approximated
by diagrams whose entire images lie in the original category. Each such
approximation is taken at a rank above the number of arrows of the diagram.
This allows the original compactness of the source object to control the
colimit comparison at the original filteredness rank.
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace HigherToposTheory.EnrichedModel.SharedSmallCore

noncomputable section

universe w v u u'

variable {C : Type u} {C' : Type u'} [Category.{w} C] [Category.{max w v} C']
  [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} C']
  {F : C ⥤ C'} (h : SharedSmallCore F)

include h

set_option backward.isDefEq.respectTransparency false

private theorem preservesColimit_coyoneda_of_essImage
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C) [IsCardinalPresentable X κ]
    {J : Type w} [SmallCategory J] [IsCardinalFiltered J κ] (D : J ⥤ C')
    (hD : ∀ j, F.essImage (D.obj j)) :
    PreservesColimit D (coyoneda.obj (op (F.obj X))) := by
  let := h.fullyFaithful.full
  let := h.fullyFaithful.faithful
  let := h.preservesColimits
  let D₀ := Functor.essImage.liftFunctor D F hD
  let H := coyoneda.obj (op (F.obj X))
  let H₀ := coyoneda.obj (op X)
  let e : F ⋙ H ≅ H₀ ⋙ uliftFunctor.{v, w} :=
    NatIso.ofComponents
      (fun Y ↦ Equiv.toIso (h.fullyFaithful.homEquiv.symm.trans Equiv.ulift.symm)) (by
        intro Y Z f
        ext g
        change ULift.up (h.fullyFaithful.preimage (g ≫ F.map f)) =
          ULift.up (h.fullyFaithful.preimage g ≫ f)
        apply congrArg ULift.up
        apply h.fullyFaithful.map_injective
        rw [h.fullyFaithful.map_preimage, F.map_comp, h.fullyFaithful.map_preimage])
  let := preservesColimitsOfShape_of_isCardinalPresentable (X := X) κ J
  have : PreservesColimit D₀ (F ⋙ H) := preservesColimit_of_natIso _ e.symm
  have : PreservesColimit (D₀ ⋙ F) H :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves F (colimit.isColimit D₀))
      (isColimitOfPreserves (F ⋙ H) (colimit.isColimit D₀))
  exact preservesColimit_of_iso_diagram H (Functor.essImage.liftFunctorCompIso D F hD)

omit h in
private def colimitComparison
    {J : Type*} [Category* J] {M N : Type*} [Category* M] [Category* N]
    [HasColimitsOfShape J M] [HasColimitsOfShape J N] (H : M ⥤ N) :
    (Functor.whiskeringRight J M N).obj H ⋙ colim ⟶ colim ⋙ H where
  app D := colimit.post D H
  naturality {D E} f := by
    apply colimit.hom_ext
    intro j
    change colimit.ι (D ⋙ H) j ≫ colimMap (Functor.whiskerRight f H) ≫ colimit.post E H =
      colimit.ι (D ⋙ H) j ≫ colimit.post D H ≫ H.map (colimMap f)
    rw [ι_colimMap_assoc, colimit.ι_post, colimit.ι_post_assoc,
      Functor.whiskerRight_app, ← H.map_comp, ← H.map_comp, ι_colimMap]

/-- The enlarged representable of an original `κ`-presentable object preserves colimits
of arbitrary enlarged diagrams on original-small `κ`-filtered shapes. -/
theorem preservesColimit_coyoneda_of_small
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C) [IsCardinalPresentable X κ]
    {J : Type w} [SmallCategory J] [IsCardinalFiltered J κ] (D : J ⥤ C') :
    PreservesColimit D (coyoneda.obj (op (F.obj X))) := by
  let J' := AsSmall.{v} J
  let e : J ≌ J' := AsSmall.equiv.{w, w, v}
  let D' := e.inverse ⋙ D
  let H := coyoneda.obj (op (F.obj X))
  let μ := Order.succ (max (max h.rank κ) (max (Cardinal.mk (Arrow J)) Cardinal.aleph0.{w}))
  have : Fact μ.IsRegular := ⟨Cardinal.isRegular_succ
    ((le_max_right (Cardinal.mk (Arrow J)) Cardinal.aleph0).trans (le_max_right _ _))⟩
  have hrank : h.rank ≤ μ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have hκμ : κ ≤ μ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := h.isCardinalLocallyPresentable_target
  have : IsCardinalLocallyPresentable C' (Cardinal.lift.{v, w} μ) :=
    IsCardinalLocallyPresentable.of_le C' (Cardinal.lift_le.2 hrank)
  have : IsCardinalLocallyPresentable (J' ⥤ C') (Cardinal.lift.{v, w} μ) :=
    isCardinalLocallyPresentable_functorCategory J' _
  have hJ' : HasCardinalLT (Arrow J') (Cardinal.lift.{v, w} μ) := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    have hEq : Cardinal.mk (Arrow J') = Cardinal.lift.{v, w} (Cardinal.mk (Arrow J)) := by
      rw [← Cardinal.mk_uLift]
      exact Cardinal.eq.2 ⟨
        { toFun := fun a ↦ ULift.up (Arrow.mk (e.inverse.map a.hom))
          invFun := fun a ↦ Arrow.mk (e.functor.map a.down.hom)
          left_inv := fun ⟨⟨l⟩, ⟨r⟩, ⟨f⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨l, r, f⟩⟩ ↦ rfl }⟩
    rw [hEq]
    exact Cardinal.lift_lt.2 (((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _))
  have : IsCardinalPresentable X μ := isCardinalPresentable_monotone C hκμ _ inferInstance
  have hFX : IsCardinalPresentable (F.obj X) (Cardinal.lift.{v, w} μ) :=
    h.isCardinalPresentable_obj μ hrank X
  obtain ⟨K, _, _, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable (J' ⥤ C') (Cardinal.lift.{v, w} μ))
      |>.exists_colimitsOfShape D'
  have : ∀ k : K, PreservesColimit (p.diag.obj k) H := fun k ↦ by
    let E := p.diag.obj k
    have : IsCardinalPresentable E (Cardinal.lift.{v, w} μ) := p.prop_diag_obj k
    have hE (j : J) : F.essImage ((e.functor ⋙ E).obj j) := by
      have : IsCardinalPresentable (E.obj (e.functor.obj j)) (Cardinal.lift.{v, w} μ) :=
        isCardinalPresentable_eval J' _ hJ' _ E
      exact h.mem_essImage_of_isCardinalPresentable μ hrank (E.obj (e.functor.obj j))
    let := h.preservesColimit_coyoneda_of_essImage κ X (e.functor ⋙ E) hE
    exact Functor.Final.preservesColimit_of_comp e.functor
  let τ := colimitComparison (J := J') H
  have hτ (k : K) : IsIso ((Functor.whiskerLeft p.diag τ).app k) := by
    change IsIso (colimit.post (p.diag.obj k) H)
    infer_instance
  have : IsIso (Functor.whiskerLeft p.diag τ) := NatIso.isIso_of_isIso_app _
  let := preservesColimitsOfShape_of_isCardinalPresentable (X := F.obj X)
    (Cardinal.lift.{v, w} μ) K
  have hpost : IsIso (colimit.post D' H) :=
    isIso_app_coconePt_of_preservesColimit p.diag τ p.cocone p.isColimit
  let : PreservesColimit D' H := preservesColimit_of_isIso_post H D'
  exact Functor.Final.preservesColimit_of_comp e.inverse

private theorem preservesColimit_coyoneda_of_essentiallySmall
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C) [IsCardinalPresentable X κ]
    {J : Type (max w v)} [SmallCategory J] [EssentiallySmall.{w} J]
    [Fact (Cardinal.lift.{v, w} κ).IsRegular] [IsCardinalFiltered J (Cardinal.lift.{v, w} κ)]
    (D : J ⥤ C') : PreservesColimit D (coyoneda.obj (op (F.obj X))) := by
  let e := (equivSmallModel.{w} J).symm
  let : IsCardinalFiltered _ (Cardinal.lift.{v, w} κ) :=
    IsCardinalFiltered.of_equivalence (Cardinal.lift.{v, w} κ) e.symm
  let : IsCardinalFiltered (SmallModel.{w} J) κ :=
    ⟨fun E hE ↦ ⟨IsCardinalFiltered.cocone (κ := Cardinal.lift.{v, w} κ) E
      ((hasCardinalLT_lift_iff _ _).2 hE)⟩⟩
  let := h.preservesColimit_coyoneda_of_small κ X (e.functor ⋙ D)
  exact Functor.Final.preservesColimit_of_comp e.functor

open Cardinal.SharplyLT Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
private theorem preservesColimit_coyoneda_of_filtered_poset
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C) [IsCardinalPresentable X κ]
    {J : Type (max w v)} [PartialOrder J]
    [Fact (Cardinal.lift.{v, w} κ).IsRegular] [IsCardinalFiltered J (Cardinal.lift.{v, w} κ)]
    (D : J ⥤ C') : PreservesColimit D (coyoneda.obj (op (F.obj X))) := by
  let H := coyoneda.obj (op (F.obj X))
  let θ := max κ (max h.rank Cardinal.aleph0.{w})
  have hκθ : κ ≤ θ := le_max_left _ _
  have hrankθ : h.rank ≤ θ := (le_max_left _ _).trans (le_max_right _ _)
  have hωθ : Cardinal.aleph0.{w} ≤ θ := (le_max_right _ _).trans (le_max_right _ _)
  let ρ := Order.succ ((2 : Cardinal.{w}) ^ θ)
  have : Fact ρ.IsRegular := ⟨Cardinal.isRegular_succ (hωθ.trans (Cardinal.cantor _).le)⟩
  have : Fact (Cardinal.lift.{v, w} ρ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let κL := Cardinal.lift.{v, w} κ
  let ρL := Cardinal.lift.{v, w} ρ
  have hSharp : κL.SharplyLT ρL := by
    have hω : Cardinal.aleph0.{max w v} ≤ Cardinal.lift.{v, w} θ := by
      rw [← Cardinal.lift_aleph0.{v,w}]
      exact Cardinal.lift_le.2 hωθ
    simpa only [ρL, ρ, κL, Cardinal.lift_succ, Cardinal.lift_two_power]
      using Cardinal.SharplyLT.succ_two_pow_of_le (Cardinal.lift_le.2 hκθ) hω
  have hθρ : θ ≤ ρ := (Cardinal.cantor θ).le.trans (Order.le_succ _)
  have : IsCardinalPresentable X ρ :=
    isCardinalPresentable_monotone C (hκθ.trans hθρ) X inferInstance
  have : IsCardinalPresentable (F.obj X) ρL :=
    h.isCardinalPresentable_obj ρ (hrankθ.trans hθρ) X
  let Y := uliftYoneda.{max w v} (C := J)
  let L := Y.leftKanExtension D
  let e : D ≅ Y ⋙ L := asIso (Y.leftKanExtensionUnit D)
  have : IsCardinalLocallyPresentable (Jᵒᵖ ⥤ Type (max w v)) κL :=
    isCardinalLocallyPresentable_functorCategory Jᵒᵖ κL
  let p : (isCardinalPresentable _ κL).ColimitOfShape J (colimit Y) :=
    ObjectProperty.ColimitOfShape.colimit Y fun _ ↦ inferInstance
  let K := Subtype (IsCardinalFilteredAndHasCardinalLT κL ρL J)
  let Q : K ⥤ C' := functor κL ρL p ⋙ L
  let q : Cocone Q := L.mapCocone (cocone κL ρL p)
  let c : Cocone (Y ⋙ L) := L.mapCocone (colimit.cocone Y)
  have hc : IsColimit c := isColimitOfPreserves L (colimit.isColimit Y)
  have hq : IsColimit q := isColimitOfPreserves L (IsCardinalFilteredAndHasCardinalLT.isColimit κL ρL p)
  let : IsCardinalFiltered K ρL :=
    isCardinalFiltered_subtype (fun A hA ↦ hSharp.exists_isCardinalFiltered_set A hA)
  let : CategoryTheory.IsFiltered K := isFiltered_of_isCardinalFiltered K ρL
  let := preservesColimitsOfShape_of_isCardinalPresentable (X := F.obj X) ρL K
  let cA (A : K) : Cocone (A.val.mono_coe.functor ⋙ Y ⋙ L) :=
    L.mapCocone (colimit.cocone (A.val.mono_coe.functor ⋙ Y))
  have hA (A : K) : IsColimit (cA A) := isColimitOfPreserves L (colimit.isColimit _)
  have hpres (A : K) : PreservesColimit (A.val.mono_coe.functor ⋙ Y ⋙ L) H := by
    have : IsCardinalFiltered A.val κL := A.prop.1
    have : HasCardinalLT (Arrow A.val) ρL :=
      (hasCardinalLT_arrow_iff_of_isThin _ _ (Cardinal.IsRegular.aleph0_le Fact.out)).2 A.prop.2
    have : Small.{w} (Arrow A.val) := ((hasCardinalLT_lift_iff _ ρ).1 this).small
    have := small_of_small_arrow.{w} A.val
    have := locallySmall_of_small_arrow.{w} A.val
    exact h.preservesColimit_coyoneda_of_essentiallySmall κ X _
  have hιπ (A : K) (j : A.val) : (cA A).ι.app j ≫ q.ι.app A = c.ι.app j.val := by
    change L.map (colimit.ι κL ρL p A j.val j.prop) ≫ L.map (colimit.π κL ρL p A) =
      L.map (p.ι.app j.val)
    rw [← L.map_comp, colimit.ι_π]
  have hιmap {A B : K} (f : A ⟶ B) (j : A.val) :
      (cA A).ι.app j ≫ Q.map f = (cA B).ι.app ⟨j.val, (leOfHom f) j.prop⟩ := by
    change L.map (colimit.ι κL ρL p A j.val j.prop) ≫ L.map (colimit.map κL ρL p (leOfHom f)) =
      L.map (colimit.ι κL ρL p B j.val ((leOfHom f) j.prop))
    rw [← L.map_comp, colimit.ι_map]
  have hfac (f : F.obj X ⟶ c.pt) :
      ∃ (j : J) (g : F.obj X ⟶ (Y ⋙ L).obj j), g ≫ c.ι.app j = f := by
    obtain ⟨A, g, hg⟩ := exists_hom_of_preservesColimit_coyoneda hq f
    let := hpres A
    obtain ⟨j, g', hg'⟩ := exists_hom_of_preservesColimit_coyoneda (hA A) g
    exact ⟨j.val, g', by rw [← hιπ A j, ← Category.assoc, hg', hg]⟩
  have heq (j : J) (f g : F.obj X ⟶ (Y ⋙ L).obj j)
      (eq : f ≫ c.ι.app j = g ≫ c.ι.app j) :
      ∃ (k : J) (a : j ⟶ k), f ≫ (Y ⋙ L).map a = g ≫ (Y ⋙ L).map a := by
    obtain ⟨B, hB, hBfiltered, hBsmall⟩ :=
      hSharp.exists_isCardinalFiltered_set {j} (hasCardinalLT_of_finite _ _
        (Cardinal.IsRegular.aleph0_le Fact.out))
    let A : K := ⟨B, hBfiltered, hBsmall⟩
    let jA : A.val := ⟨j, hB (by simp)⟩
    obtain ⟨B, a, ha⟩ := exists_eq_of_preservesColimit_coyoneda_self hq
      (f ≫ (cA A).ι.app jA) (g ≫ (cA A).ι.app jA)
      (by simpa only [Category.assoc, hιπ] using eq)
    let jB : B.val := ⟨j, (leOfHom a) jA.prop⟩
    have ha' : f ≫ (cA B).ι.app jB = g ≫ (cA B).ι.app jB := by
      simpa only [Category.assoc, hιmap] using ha
    let := hpres B
    let : CategoryTheory.IsFiltered B.val := by
      let : IsCardinalFiltered B.val κL := B.prop.1
      exact isFiltered_of_isCardinalFiltered B.val κL
    obtain ⟨k, b, hb⟩ :=
      exists_eq_of_preservesColimit_coyoneda_self (X := F.obj X) (i := jB) (hA B) f g ha'
    exact ⟨k.val, B.val.mono_coe.functor.map b, hb⟩
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κL
  have : PreservesColimit (Y ⋙ L) H := by
    apply preservesColimit_of_preserves_colimit_cocone hc
    refine ((Types.isColimit_iff_coconeTypesIsColimit _).2 ?_).some
    refine ⟨fun f g hfg ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨j, f, rfl⟩ := Functor.ιColimitType_jointly_surjective _ f
      obtain ⟨k, g, rfl⟩ := Functor.ιColimitType_jointly_surjective _ g
      change f ≫ c.ι.app j = g ≫ c.ι.app k at hfg
      obtain ⟨q, a, ha⟩ := heq _
        (f ≫ (Y ⋙ L).map (IsFiltered.leftToMax j k))
        (g ≫ (Y ⋙ L).map (IsFiltered.rightToMax j k))
        (by simpa only [Category.assoc, c.w] using hfg)
      apply Functor.ιColimitType_eq_of_map_eq_map _ _ _
        (IsFiltered.leftToMax j k ≫ a) (IsFiltered.rightToMax j k ≫ a)
      change f ≫ (Y ⋙ L).map (IsFiltered.leftToMax j k ≫ a) =
        g ≫ (Y ⋙ L).map (IsFiltered.rightToMax j k ≫ a)
      simpa only [Functor.map_comp, Category.assoc] using ha
    · obtain ⟨j, f, rfl⟩ := hfac g
      exact ⟨Functor.ιColimitType _ j f, rfl⟩
  exact preservesColimit_of_iso_diagram H e.symm

/-- A shared-core enlargement preserves original presentability at every regular
rank. The auxiliary larger ranks used to approximate a particular filtered
diagram do not enter the resulting presentability rank. -/
theorem isCardinalPresentable_obj_at_source_rank
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C) [IsCardinalPresentable X κ] :
    letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalPresentable (F.obj X) (Cardinal.lift.{v, w} κ) := by
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  constructor
  intro J _ _
  constructor
  intro D
  obtain ⟨P, _, _, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed J (Cardinal.lift.{v, w} κ)
  let := h.preservesColimit_coyoneda_of_filtered_poset κ X (e ⋙ D)
  exact Functor.Final.preservesColimit_of_comp e

/-- The image of an original strong generator of presentable objects is still
a strong generator. The proof can compare both generators at a larger rank. -/
theorem isStrongGenerator_map
    {κ : Cardinal.{w}} [Fact κ.IsRegular] (P : ObjectProperty C) [ObjectProperty.Small.{w} P]
    (hP : P.IsStrongGenerator) (hpres : P ≤ isCardinalPresentable C κ) :
    (P.map F).IsStrongGenerator := by
  let := h.preservesColimits
  have hr : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : IsLocallyPresentable.{max w v} C' := ⟨_, hr, h.isCardinalLocallyPresentable_target⟩
  have := hasLimitsOfSize_of_isLocallyPresentable (C := C')
  let μ := Order.succ (max (max h.rank κ) Cardinal.aleph0.{w})
  have : Fact μ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  have hrank : h.rank ≤ μ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have hκ : κ ≤ μ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have hp (X : C) (hX : P X) : IsCardinalPresentable X μ :=
    isCardinalPresentable_monotone C hκ X (hpres X hX)
  have detect {U V : C'} (m : U ⟶ V) [Mono m]
      (hm : ∀ Y, (P.map F) Y → Function.Surjective (fun (f : Y ⟶ U) ↦ f ≫ m)) : IsIso m := by
    let Q : ObjectProperty C' := fun Y ↦ Function.Surjective (fun (f : Y ⟶ U) ↦ f ≫ m)
    have : Q.IsClosedUnderIsomorphisms := ⟨by
      intro Y Z e hY f
      obtain ⟨g, hg⟩ := hY (e.hom ≫ f)
      refine ⟨e.inv ≫ g, ?_⟩
      change g ≫ m = e.hom ≫ f at hg
      change (e.inv ≫ g) ≫ m = f
      rw [Category.assoc, hg, Iso.inv_hom_id_assoc]⟩
    have hclosed (J : Type w) [SmallCategory J] : Q.IsClosedUnderColimitsOfShape J := ⟨by
      rintro Y ⟨p⟩ f
      choose φ hφ using fun j ↦ p.prop_diag_obj j (p.ι.app j ≫ f)
      change ∀ j, φ j ≫ m = p.ι.app j ≫ f at hφ
      let c : Cocone p.diag := Cocone.mk U
        { app := φ
          naturality := fun j k a ↦ (cancel_mono m).1 (by
            rw [Functor.const_obj_map]
            calc
              (p.diag.map a ≫ φ k) ≫ m = p.diag.map a ≫ (φ k ≫ m) := Category.assoc _ _ _
              _ = p.diag.map a ≫ (p.ι.app k ≫ f) := congrArg (p.diag.map a ≫ ·) (hφ k)
              _ = p.ι.app j ≫ f := p.w_assoc a f
              _ = φ j ≫ m := (hφ j).symm
              _ = (φ j ≫ 𝟙 U) ≫ m := congrArg (· ≫ m) (Category.comp_id (φ j)).symm) }
      refine ⟨p.isColimit.desc c, p.isColimit.hom_ext (fun j ↦ ?_)⟩
      rw [p.isColimit.fac_assoc]
      exact hφ j⟩
    have hQ : P.colimitsCardinalClosure μ ≤ Q.inverseImage F :=
      P.colimitsCardinalClosure_le μ (fun J _ _ ↦ by let := hclosed J; infer_instance)
        (fun Y hY ↦ hm (F.obj Y) (ObjectProperty.prop_map_obj P F hY))
    apply h.image_strong.isIso_of_mono m
    rintro Y ⟨Y₀, hY₀, ⟨e⟩⟩
    have hYμ : IsCardinalPresentable Y₀ μ :=
      isCardinalPresentable_monotone C hrank Y₀ (h.generator_presentable Y₀ hY₀)
    rw [← IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hP hp] at hQ
    exact Q.prop_of_iso e (hQ Y₀ hYμ)
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨?_, fun _ _ i _ ↦ detect i⟩
  intro U V f g hfg
  have : IsIso (equalizer.ι f g) := detect _ (fun T hT k ↦
    ⟨equalizer.lift k (hfg T hT k), equalizer.lift_ι _ _⟩)
  exact (cancel_epi (equalizer.ι f g)).1 (equalizer.condition f g)

/-- A source presentability rank can be used for the shared core of every
compatible enlargement. -/
theorem exists_core_of_source_rank (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] :
    ∃ core : SharedSmallCore F, core.rank = κ := by
  obtain ⟨P, hPsm, hP, hpres⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).1 inferInstance
  refine ⟨{
    fullyFaithful := h.fullyFaithful
    preservesColimits := h.preservesColimits
    rank := κ
    rank_regular := inferInstance
    generator := P
    generator_small := hPsm
    generator_strong := hP
    generator_presentable := hpres
    image_strong := h.isStrongGenerator_map P hP hpres
    image_presentable := ?_ }, rfl⟩
  rintro Y ⟨X, hX, ⟨e⟩⟩
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := hpres X hX
  have := h.isCardinalPresentable_obj_at_source_rank κ X
  exact isCardinalPresentable_of_iso e _

end

end HigherToposTheory.EnrichedModel.SharedSmallCore

namespace HigherToposTheory.EnrichedModel.CompatibleModelEnlargement

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open HigherToposTheory.WeakExponentialLimit

universe w v u u'

attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S]
  [SymmetricCategory S] [ModelCategory S] (hS : IsExcellentModelCategory S)

/-- The small stability threshold is chosen from the original excellent model
category and indexing poset before any compatible enlargement is supplied. -/
theorem exists_uniform_small_stabilityCardinal (A : Type w) [PartialOrder A] [OrderTop A] :
    ∃ κ_stab : Cardinal.{w},
      ∀ (T : Type u') [Category.{max w v} T] [CartesianMonoidalCategory T] [SymmetricCategory T]
        [ModelCategory T] (L : S ⥤ T) [L.Monoidal] (hT : IsExcellentModelCategory T)
        (_ : CompatibleModelEnlargement hS hT L),
      letI := hT.preservesColimits_tensorLeft
      letI := hT.preservesColimits_tensorRight
      letI : ∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X) := fun X ↦ by
        let : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
          preservesSmallestColimits_of_preservesColimits (tensorLeft X)
        infer_instance
      letI : ∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X) := fun X ↦ by
        let : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
          preservesSmallestColimits_of_preservesColimits (tensorRight X)
        infer_instance
      letI := hT.weakEquivalences_isMonoidal
      letI := hT.enrichedModel
      letI := hT.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} T)
      letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} T) :=
        hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
      ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ_stab ≤ κ →
        letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
        ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)]
          (Z : I ⥤ Aᵒᵖ ⥤ EnrichedCat.{max w v, u', max w v} T) (c : Cocone Z),
          IsColimit c → (∀ j, IsHomotopyLimit (topCone (Z.obj j))) →
            IsHomotopyLimit (topCone c.pt) := by
  have := hS.isLocallyPresentable
  have := hS.preservesColimits_tensorLeft
  have := hS.preservesColimits_tensorRight
  have : ∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X) := fun X ↦ by
    let : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      preservesSmallestColimits_of_preservesColimits (tensorLeft X)
    infer_instance
  have : ∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X) := fun X ↦ by
    let : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      preservesSmallestColimits_of_preservesColimits (tensorRight X)
    infer_instance
  have := hS.weakEquivalences_isMonoidal
  obtain ⟨σ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} S
  obtain ⟨κ_stab, hκ⟩ :=
    exists_uniform_small_stabilityCardinal_of_core_bound.{w, v, u, u'} (hS := hS) σ A
  refine ⟨κ_stab, ?_⟩
  intro T _ _ _ _ L _ hT e
  have := hT.isLocallyPresentable
  obtain ⟨core, hcore⟩ := e.core.exists_core_of_source_rank σ
  let e' : CompatibleModelEnlargement hS hT L := { e with core := core }
  exact hκ T L hT e' hcore.le

end HigherToposTheory.EnrichedModel.CompatibleModelEnlargement
