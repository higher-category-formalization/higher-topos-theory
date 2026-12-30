module

public import HigherToposTheory.Chapter7.SpectralQuotientSheafDescent

import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Wide-neighborhood readback and specialization of stalks

On a calibrated rational chart, containing the whole fiber of every rank-one point of
a domain is the geometric wide-neighborhood condition. For a closed map it is equivalent
to containing a saturated open neighborhood of the domain. On a compact prespectral space
a compact domain also admits the equivalent description by a compact open complementary
member of a cover.

The readback is the restriction cocone on the original opens. The criterion uses its being
a colimit for a basis of domains. This is the section condition of de Jong and van der Put,
[Étale Cohomology of Rigid Analytic Spaces, §2.3](https://ems.press/content/serial-article-files/25781#page=7),
in its wide-neighborhood formulation. Readback on a basis implies the stalk criterion.
Conversely, overconvergent stalks give readback on compact opens by finite shrinking
and the generic germ comparison. The rational enlargements on a calibrated chart
are treated in `CalibratedRationalOverconvergence`.
-/

public section

open CategoryTheory Limits Opposite Set TopCat TopologicalSpace Topology

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

/-- Every point over a rank-one point of `K` belongs to `V`. -/
@[expose] def IsWideNeighborhood (K V : Opens X) : Prop :=
  p ⁻¹' (p '' (K : Set X)) ⊆ (V : Set X)

theorem IsWideNeighborhood.le {K V : Opens X} (h : IsWideNeighborhood p K V) : K ≤ V :=
  fun x hx ↦ h ⟨x, hx, rfl⟩

/-- The original neighborhoods with their original inclusions. -/
abbrev WideNeighborhoods (K : Opens X) := {V : Opens X // IsWideNeighborhood p K V}

private instance (K : Opens X) : IsCodirectedOrder (WideNeighborhoods p K) where
  directed U V := by
    refine ⟨⟨U.val ⊓ V.val, fun _ hx ↦ ⟨U.property hx, V.property hx⟩⟩, ?_, ?_⟩
    · exact (inf_le_left : U.val ⊓ V.val ≤ U.val)
    · exact (inf_le_right : U.val ⊓ V.val ≤ V.val)

private instance (K : Opens X) : IsCofilteredOrEmpty (WideNeighborhoods p K) :=
  isCofilteredOrEmpty_of_directed_ge _

instance (K : Opens X) : IsFilteredOrEmpty (WideNeighborhoods p K)ᵒᵖ := inferInstance

/-- The actual restriction diagram on the wide neighborhoods of a domain. -/
abbrev wideNeighborhoodDiagram (F : X.Presheaf (Type u)) (K : Opens X) :
    (WideNeighborhoods p K)ᵒᵖ ⥤ Type u :=
  (Monotone.functor (f := fun V : WideNeighborhoods p K ↦ V.val) (fun _ _ h ↦ h)).op ⋙ F

/-- Restriction from the wide neighborhoods to the original domain. -/
abbrev wideNeighborhoodReadback (F : X.Presheaf (Type u)) (K : Opens X) :
    Cocone (wideNeighborhoodDiagram p F K) where
  pt := F.obj (op K)
  ι.app V := F.map (homOfLE (V.unop.property.le p)).op
  ι.naturality U V f := by
    dsimp [wideNeighborhoodDiagram]
    rw [Category.comp_id, ← F.map_comp]
    congr 1

/-- The wide-neighborhood condition is equivalent to having an intermediate open
pulled back from the rank-one space. -/
theorem isWideNeighborhood_iff_exists_preimage (hc : IsClosedMap p) {K V : Opens X} :
    IsWideNeighborhood p K V ↔
      ∃ W : Opens Y, K ≤ (Opens.map p).obj W ∧ (Opens.map p).obj W ≤ V := by
  constructor
  · intro h
    let W : Opens Y := ⟨Set.kernImage p V, isClosedMap_iff_kernImage.1 hc V.isOpen⟩
    exact ⟨W, fun _ hx _ he ↦ h ⟨_, hx, he.symm⟩, fun _ hx ↦ hx rfl⟩
  · rintro ⟨W, hKW, hWV⟩ x ⟨z, hz, he⟩
    exact hWV (show p x ∈ W by rw [← he]; exact hKW hz)

/-- On the compact chart the wide condition says that `V` and a compact open whose
rank-one image avoids the domain form a cover. -/
theorem isWideNeighborhood_iff_compact_cover [CompactSpace X] [PrespectralSpace X]
    [T2Space Y] {K V : Opens X} (hK : IsCompact (K : Set X)) :
    IsWideNeighborhood p K V ↔
      ∃ C : Opens X, IsCompact (C : Set X) ∧ V ⊔ C = ⊤ ∧
        Disjoint (p '' (K : Set X)) (p '' (C : Set X)) := by
  constructor
  · intro h
    have ho : IsOpen (p ⁻¹' (p '' (K : Set X))ᶜ) :=
      (hK.image p.hom.continuous).isClosed.isOpen_compl.preimage p.hom.continuous
    have hsub : (V : Set X)ᶜ ⊆ p ⁻¹' (p '' (K : Set X))ᶜ :=
      fun _ hx hk ↦ hx (h hk)
    obtain ⟨C, hCc, hCo, hVC, hC⟩ :=
      PrespectralSpace.exists_isCompact_and_isOpen_between
        V.isOpen.isClosed_compl.isCompact ho hsub
    refine ⟨⟨C, hCo⟩, hCc, top_le_iff.mp (fun x _ ↦ ?_), ?_⟩
    · exact or_iff_not_imp_left.mpr (fun hx ↦ hVC hx)
    · refine Set.disjoint_left.mpr ?_
      rintro y hy ⟨x, hx, rfl⟩
      exact hC hx hy
  · rintro ⟨C, _, hcover, hd⟩ x hx
    have hx' : x ∈ V ⊔ C := hcover ▸ Opens.mem_top x
    exact hx'.resolve_right (fun hC ↦ Set.disjoint_left.mp hd hx ⟨x, hC, rfl⟩)

variable (η : Y → X) (hgen : ∀ x : X, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)

include hη in
set_option backward.isDefEq.respectTransparency false in
/-- Readback from wide neighborhoods on a basis implies that the actual generization
maps of stalks are bijective. The basis may be taken to be the original rational domains
when they present the chart topology. -/
theorem overconvergent_of_wideNeighborhoodReadback (hc : IsClosedMap p)
    {B : Set (Opens X)} (hB : Opens.IsBasis B) (F : X.Sheaf (Type u))
    (hF : ∀ K ∈ B, Nonempty (IsColimit (wideNeighborhoodReadback p F.presheaf K))) :
    Overconvergent p η hgen F := by
  rw [overconvergent_iff_bijective]
  intro x
  have extendGerm (z : X) (g : F.presheaf.stalk z) :
      ∃ (V : Opens Y) (hz : p z ∈ V) (s : F.presheaf.obj (op ((Opens.map p).obj V))),
        F.presheaf.germ _ z hz s = g := by
    obtain ⟨K, hz, hKB, s, rfl⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB F.presheaf z g
    obtain ⟨W, t, ht⟩ := Types.jointly_surjective_of_isColimit (hF K hKB).some s
    change F.presheaf.map (homOfLE (W.unop.property.le p)).op t = s at ht
    obtain ⟨V, hKV, hVW⟩ := (isWideNeighborhood_iff_exists_preimage p hc).1 W.unop.property
    refine ⟨V, hKV hz, F.presheaf.map (homOfLE hVW).op t, ?_⟩
    rw [F.presheaf.germ_res_apply, ← ht]
    exact (F.presheaf.germ_res_apply (homOfLE (W.unop.property.le p)) z hz t).symm
  constructor
  · intro a b hab
    obtain ⟨V, hxV, s, rfl⟩ := extendGerm x a
    obtain ⟨W, hxW, t, rfl⟩ := extendGerm x b
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      F.presheaf.germ_stalkSpecializes, F.presheaf.germ_stalkSpecializes] at hab
    obtain ⟨U, hηU, i, j, hst⟩ := F.presheaf.germ_eq _ _ _ s t hab
    obtain ⟨K, hKB, hηK, hKU⟩ := Opens.isBasis_iff_nbhd.mp hB hηU
    let R : Opens X := (Opens.map p).obj (V ⊓ W)
    have rV : R ≤ (Opens.map p).obj V := fun _ hz ↦ hz.1
    have rW : R ≤ (Opens.map p).obj W := fun _ hz ↦ hz.2
    have hKR : K ≤ R := fun _ hz ↦ ⟨i.le (hKU hz), j.le (hKU hz)⟩
    have hWide : IsWideNeighborhood p K R := fun z ⟨z', hz', he⟩ ↦
      show p z ∈ V ⊓ W by rw [← he]; exact hKR hz'
    let r : WideNeighborhoods p K := ⟨R, hWide⟩
    let s' := F.presheaf.map (homOfLE rV).op s
    let t' := F.presheaf.map (homOfLE rW).op t
    have he : (wideNeighborhoodReadback p F.presheaf K).ι.app (op r) s' =
        (wideNeighborhoodReadback p F.presheaf K).ι.app (op r) t' := by
      change F.presheaf.map (homOfLE hKR).op s' = F.presheaf.map (homOfLE hKR).op t'
      dsimp only [s', t']
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      calc
        _ = F.presheaf.map (homOfLE hKU).op (F.presheaf.map i.op s) := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
          rfl
        _ = F.presheaf.map (homOfLE hKU).op (F.presheaf.map j.op t) := congrArg _ hst
        _ = _ := by rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
    obtain ⟨J, f, g, hfg⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff _ (hF K hKB).some).1 he
    have hxJ : x ∈ J.unop.val := J.unop.property ⟨η (p x), hηK, hη (p x)⟩
    have hf : J.unop.val ≤ R := f.unop.le
    have hg : J.unop.val ≤ R := g.unop.le
    have hfg' : F.presheaf.map (homOfLE hf).op s' = F.presheaf.map (homOfLE hg).op t' := hfg
    have h := F.presheaf.germ_ext (hxU := hf hxJ) (hxV := hg hxJ) _ hxJ (homOfLE hf) (homOfLE hg) hfg'
    rwa [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply] at h
  · intro g
    obtain ⟨V, hηV, s, rfl⟩ := extendGerm (η (p x)) g
    have hxV : p x ∈ V := hη (p x) ▸ hηV
    refine ⟨F.presheaf.germ _ x hxV s, ?_⟩
    rw [← ConcreteCategory.comp_apply, F.presheaf.germ_stalkSpecializes]

variable (F : X.Sheaf (Type u))

private def germAgreement {Z : TopCat.{u}} (F : Z.Presheaf (Type u)) {U V : Opens Z}
    (s : F.obj (op U)) (t : F.obj (op V)) : Opens Z :=
  ⨆ W : {W : Opens Z // ∃ (i : W ⟶ U) (j : W ⟶ V), F.map i.op s = F.map j.op t}, W.val

private theorem mem_germAgreement {Z : TopCat.{u}} (F : Z.Presheaf (Type u)) {U V : Opens Z}
    (s : F.obj (op U)) (t : F.obj (op V)) (x : Z) :
    x ∈ germAgreement F s t ↔
      ∃ (hxU : x ∈ U) (hxV : x ∈ V), F.germ U x hxU s = F.germ V x hxV t := by
  constructor
  · intro h
    obtain ⟨W, hxW⟩ := Opens.mem_iSup.1 h
    obtain ⟨i, j, hj⟩ := W.property
    exact ⟨i.le hxW, j.le hxW, F.germ_ext _ hxW i j hj⟩
  · rintro ⟨hxU, hxV, h⟩
    obtain ⟨W, hxW, i, j, hW⟩ := F.germ_eq x hxU hxV s t h
    exact Opens.mem_iSup.2 ⟨⟨W, i, j, hW⟩, hxW⟩

private theorem germ_eq_of_same_generic (hF : Overconvergent p η hgen F)
    {x z : X} (e : p z = p x) {U V : Opens X}
    (hxU : x ∈ U) (hxV : x ∈ V) (hzU : z ∈ U) (hzV : z ∈ V)
    (s : F.presheaf.obj (op U)) (t : F.presheaf.obj (op V))
    (hg : F.presheaf.germ U z hzU s = F.presheaf.germ V z hzV t) :
    F.presheaf.germ U x hxU s = F.presheaf.germ V x hxV t := by
  apply ((overconvergent_iff_bijective p η hgen F).1 hF x).1
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    F.presheaf.germ_stalkSpecializes, F.presheaf.germ_stalkSpecializes]
  have h := congrArg (F.presheaf.stalkSpecializes (hgen z)) hg
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    F.presheaf.germ_stalkSpecializes, F.presheaf.germ_stalkSpecializes] at h
  have hm : η (p z) ∈ germAgreement F.presheaf s t :=
    (mem_germAgreement _ _ _ _).2 ⟨_, _, h⟩
  rw [e] at hm
  exact ((mem_germAgreement _ _ _ _).1 hm).choose_spec.choose_spec

set_option backward.isDefEq.respectTransparency false in
private theorem wideReadback_injective (hF : Overconvergent p η hgen F)
    (K : Opens X) (V W : WideNeighborhoods p K)
    (s : F.presheaf.obj (op V.val)) (t : F.presheaf.obj (op W.val))
    (h : F.presheaf.map (homOfLE (V.property.le p)).op s =
      F.presheaf.map (homOfLE (W.property.le p)).op t) :
    ∃ (J : WideNeighborhoods p K) (i : J.val ⟶ V.val) (j : J.val ⟶ W.val),
      F.presheaf.map i.op s = F.presheaf.map j.op t := by
  let E := germAgreement F.presheaf s t
  have hE : IsWideNeighborhood p K E := by
    rintro x ⟨z, hz, he⟩
    have hxV := V.property ⟨z, hz, he⟩
    have hxW := W.property ⟨z, hz, he⟩
    have hzV := V.property.le p hz
    have hzW := W.property.le p hz
    have hh := congrArg (F.presheaf.germ K z hz) h
    rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply] at hh
    exact (mem_germAgreement _ _ _ _).2 ⟨hxV, hxW,
      germ_eq_of_same_generic p η hgen F hF he hxV hxW hzV hzW s t hh⟩
  let i : E ⟶ V.val := homOfLE fun x hx ↦ ((mem_germAgreement _ _ _ x).1 hx).choose
  let j : E ⟶ W.val := homOfLE fun x hx ↦ ((mem_germAgreement _ _ _ x).1 hx).choose_spec.choose
  refine ⟨⟨E, hE⟩, i, j, ?_⟩
  apply TopCat.Presheaf.section_ext F E
  intro x hx
  rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply]
  exact ((mem_germAgreement _ _ _ x).1 hx).choose_spec.choose_spec

variable [CompactSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X] [T2Space Y]

include hη in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_local_readback (hc : IsClosedMap p) (hF : Overconvergent p η hgen F)
    {K : Opens X} (hK : IsCompact (K : Set X)) (s : F.presheaf.obj (op K))
    {y : Y} (hy : y ∈ p '' (K : Set X)) :
    ∃ (U : Opens Y) (_ : y ∈ U) (t : F.presheaf.obj (op ((Opens.map p).obj U))),
      ∀ (x : X) (hx : x ∈ K) (hu : p x ∈ U),
        F.presheaf.germ K x hx s = F.presheaf.germ _ x hu t := by
  let G := (TopCat.Presheaf.pushforward (Type u) p).obj F.presheaf
  obtain ⟨z, hz, he⟩ := hy
  have hz' : η y ∈ K := by
    rw [← he]
    exact (hgen z).mem_open K.isOpen hz
  obtain ⟨a, ha⟩ := (stalkPushforward_generic_bijective p η hgen hη hc F hF y).2
    (F.presheaf.germ K (η y) hz' s)
  obtain ⟨U, hU, t, ht⟩ := G.exists_germ_eq a
  rw [← ht, ← ConcreteCategory.comp_apply] at ha
  erw [TopCat.Presheaf.stalkPushforward_germ] at ha
  let V := (Opens.map p).obj U
  let E := germAgreement F.presheaf s t
  have hEy : ∀ x ∈ K, p x = y → x ∈ E := by
    intro x hx he
    have hu : p x ∈ U := he.symm ▸ (hη y ▸ hU)
    have het : p (η y) = p x := (hη y).trans he.symm
    exact (mem_germAgreement _ _ _ _).2 ⟨hx, hu,
      germ_eq_of_same_generic p η hgen F hF het hx hu hz' hU s t ha.symm⟩
  let B : Opens Y := ⟨(p '' ((K : Set X) \ E))ᶜ,
    ((hK.diff E.isOpen).image p.hom.continuous).isClosed.isOpen_compl⟩
  let U' := U ⊓ B
  have hyB : y ∈ B := fun ⟨x, hx, he⟩ ↦ hx.2 (hEy x hx.1 he)
  let i : (Opens.map p).obj U' ⟶ V := (Opens.map p).map (homOfLE inf_le_left)
  refine ⟨U', ⟨hη y ▸ hU, hyB⟩, F.presheaf.map i.op t, ?_⟩
  intro x hx hu
  have hxE : x ∈ E := by
    by_contra hn
    exact hu.2 ⟨x, ⟨hx, hn⟩, rfl⟩
  rw [F.presheaf.germ_res_apply]
  exact ((mem_germAgreement _ _ _ _).1 hxE).choose_spec.choose_spec

include hη in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_wide_extension [RegularSpace Y] (hc : IsClosedMap p)
    (hF : Overconvergent p η hgen F)
    {K : Opens X} (hK : IsCompact (K : Set X)) (s : F.presheaf.obj (op K)) :
    ∃ (V : WideNeighborhoods p K) (t : F.presheaf.obj (op V.val)),
      s = F.presheaf.map (homOfLE (V.property.le p)).op t := by
  classical
  let G := (TopCat.Sheaf.pushforward (Type u) p).obj F
  let T := p '' (K : Set X)
  have hT : IsCompact T := hK.image p.hom.continuous
  have hlocal (y : T) : ∃ (U : Opens Y) (_ : y.val ∈ U)
      (t : G.presheaf.obj (op U)),
      ∀ (x : X) (hx : x ∈ K) (hu : p x ∈ U),
        F.presheaf.germ K x hx s = F.presheaf.germ _ x hu t :=
    exists_local_readback p η hgen hη F hc hF hK s y.property
  choose U hyU t ht using hlocal
  have hsmall (y : T) : ∃ W : Opens Y, y.val ∈ W ∧ closure (W : Set Y) ⊆ U y := by
    obtain ⟨W, hWo, hyW, hW⟩ := isCompact_singleton.exists_isOpen_closure_subset
      ((U y).isOpen.mem_nhdsSet.mpr (singleton_subset_iff.mpr (hyU y)))
    exact ⟨⟨W, hWo⟩, hyW (mem_singleton _), hW⟩
  choose W hyW hW using hsmall
  obtain ⟨J, hJ⟩ := hT.elim_finite_subcover (fun y ↦ (W y : Set Y))
    (fun y ↦ (W y).isOpen) (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyW ⟨y, hy⟩⟩)
  let E (i j : J) := germAgreement G.presheaf (t i.val) (t j.val)
  let B (i j : J) : Set Y := (closure (W i.val : Set Y) ∩ closure (W j.val : Set Y)) \ E i j
  have hB (i j : J) : IsClosed (B i j) :=
    (isClosed_closure.inter isClosed_closure).inter (E i j).isOpen.isClosed_compl
  let A : Opens Y := ⟨(⋃ i : J, ⋃ j : J, B i j)ᶜ,
    (isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite (hB i)).isOpen_compl⟩
  have hTA : T ⊆ A := by
    intro y hy hB'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hB'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hi
    have hiU : y ∈ U i.val := hW i.val hj.1.1
    have hjU : y ∈ U j.val := hW j.val hj.1.2
    obtain ⟨x, hx, he⟩ := hy
    have hxη : η y ∈ K := by rw [← he]; exact (hgen x).mem_open K.isOpen hx
    have hiη : p (η y) ∈ U i.val := by rw [hη y]; exact hiU
    have hjη : p (η y) ∈ U j.val := by rw [hη y]; exact hjU
    apply hj.2
    have hgi : G.presheaf.germ (U i.val) (p (η y)) hiη (t i.val) =
        G.presheaf.germ (U j.val) (p (η y)) hjη (t j.val) := by
      apply (stalkPushforward_generic_bijective p η hgen hη hc F hF y).1
      let P := (TopCat.Presheaf.pushforward (Type u) p).obj F.presheaf
      change F.presheaf.stalkPushforward (Type u) p (η y) (P.germ _ _ hiη (t i.val)) =
        F.presheaf.stalkPushforward (Type u) p (η y) (P.germ _ _ hjη (t j.val))
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
      erw [TopCat.Presheaf.stalkPushforward_germ, TopCat.Presheaf.stalkPushforward_germ]
      exact (ht i.val (η y) hxη hiη).symm.trans (ht j.val (η y) hxη hjη)
    have hm : p (η y) ∈ E i j := (mem_germAgreement _ _ _ _).2 ⟨hiη, hjη, hgi⟩
    rwa [hη y] at hm
  let O (i : J) := W i.val ⊓ A
  let f (i : J) : O i ⟶ U i.val :=
    homOfLE fun _ h ↦ hW i.val (subset_closure h.1)
  let r (i : J) := G.presheaf.map (f i).op (t i.val)
  have hcompat : TopCat.Presheaf.IsCompatible G.presheaf O r := by
    intro i j
    apply TopCat.Presheaf.section_ext G (O i ⊓ O j)
    intro y hy
    have he : y ∈ E i j := by
      by_contra hn
      exact hy.1.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j,
        ⟨⟨subset_closure hy.1.1, subset_closure hy.2.1⟩, hn⟩⟩⟩)
    simp only [r, G.presheaf.germ_res_apply]
    exact ((mem_germAgreement _ _ _ _).1 he).choose_spec.choose_spec
  obtain ⟨b, hb, -⟩ := G.existsUnique_gluing O r hcompat
  let V := (Opens.map p).obj (⨆ i, O i)
  have hwide : IsWideNeighborhood p K V := by
    rintro x ⟨z, hz, he⟩
    have hpx : p x ∈ T := ⟨z, hz, he⟩
    obtain ⟨i, hiJ, hi⟩ := mem_iUnion₂.1 (hJ hpx)
    exact Opens.mem_iSup.2 ⟨⟨i, hiJ⟩, hi, hTA hpx⟩
  refine ⟨⟨V, hwide⟩, b, ?_⟩
  apply TopCat.Presheaf.section_ext F K
  intro x hx
  have hxV := hwide.le p hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hxV
  have hgb : F.presheaf.germ _ x hi (r i) = F.presheaf.germ V x hxV b := by
    have hbi : F.presheaf.map ((Opens.map p).map (homOfLE (le_iSup O i))).op b = r i := hb i
    have h := congrArg (F.presheaf.germ ((Opens.map p).obj (O i)) x hi) hbi.symm
    exact h.trans (F.presheaf.germ_res_apply ((Opens.map p).map (homOfLE (le_iSup O i))) x hi b)
  rw [F.presheaf.germ_res_apply, ← hgb]
  change _ = F.presheaf.germ ((Opens.map p).obj (O i)) x hi
    (F.presheaf.map ((Opens.map p).map (f i)).op (t i.val))
  rw [F.presheaf.germ_res_apply]
  exact ht i.val x hx ((f i).le hi)

include hη in
set_option backward.isDefEq.respectTransparency false in
/-- Overconvergence in terms of the actual generization maps implies the
wide-neighborhood colimit formula on every compact open. -/
theorem wideNeighborhoodReadback_of_overconvergent [RegularSpace Y]
    (hc : IsClosedMap p) (hF : Overconvergent p η hgen F)
    (K : Opens X) (hK : IsCompact (K : Set X)) :
    Nonempty (IsColimit (wideNeighborhoodReadback p F.presheaf K)) := by
  refine ⟨Types.FilteredColimit.isColimitOf _ _ (fun s ↦ ?_) (fun U V s t h ↦ ?_)⟩
  · obtain ⟨V, t, ht⟩ := exists_wide_extension p η hgen hη F hc hF hK s
    exact ⟨op V, t, ht⟩
  · obtain ⟨J, f, g, hf⟩ := wideReadback_injective p η hgen F hF K U.unop V.unop s t h
    exact ⟨op J, (homOfLE f.le).op, (homOfLE g.le).op, hf⟩

end HigherToposTheory.SpectralQuotientSheafDescent
