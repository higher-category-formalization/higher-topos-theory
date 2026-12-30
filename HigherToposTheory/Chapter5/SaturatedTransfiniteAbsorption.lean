module

public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.AdjointCompactObjects

import all HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import all HigherToposTheory.Chapter5.SaturatedOrdinaryNervePushout
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# A small object argument for saturated classes

Let `S` be a saturated class of arrows ([HTT Definition
5.5.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=503)) in a quasicategory `D` with small
colimits and small sets of morphisms in the homotopy category, and let `t i : a i → b i` be a small
family of arrows in `S` whose sources are `κ`-compact.
`IsSaturated.exists_edge_forall_exists_extension` gives, for every object `x`, an arrow `x → y` in
`S` such that each `a i → y` extends along `t i` in the homotopy category.

The object `y` is the colimit of a chain indexed by a well-ordered set `J` whose nerve is
`κ`-filtered. Each step is a pushout of a coproduct of arrows `t i`, one for each class of maps
`a i → z`. The chain is built by transfinite recursion on initial segments of `J`.
Compactness lets every map `a i → y` factor through some stage of the chain, and the next stage
contains the extension.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (nerveSubsetInclusion exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

variable {D : SSet.{u}}

namespace SaturatedAbsorption

/-! ### Diagrams on the nerve of a partially ordered set, in the homotopy category -/

/-- The value of a diagram on the nerve of a partially ordered set. -/
private def pt {A : Type u} [PartialOrder A] (G : nerve A ⟶ D) (a : A) : D _⦋0⦌ :=
  SSet.yonedaEquiv (nerveLEVertex a ≫ G)

/-- The edge of a diagram on the nerve of a partially ordered set. -/
private def ed {A : Type u} [PartialOrder A] (G : nerve A ⟶ D) {a b : A} (h : a ≤ b) :
    Edge (pt G a) (pt G b) :=
  Edge.mk (SSet.yonedaEquiv (nerveLEEdge h ≫ G))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, δ_one_nerveLEEdge_assoc]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, δ_zero_nerveLEEdge_assoc]; rfl)

private theorem symm_ed {A : Type u} [PartialOrder A] (G : nerve A ⟶ D) {a b : A} (h : a ≤ b) :
    SSet.yonedaEquiv.symm (ed G h).edge = nerveLEEdge h ≫ G :=
  Equiv.symm_apply_apply _ _

/-- The class of the edge of a diagram in the homotopy category. -/
private def ar {A : Type u} [PartialOrder A] (G : nerve A ⟶ D) {a b : A} (h : a ≤ b) :
    HomotopyCategory.mk (pt G a) ⟶ HomotopyCategory.mk (pt G b) :=
  homMk (ed G h)

private theorem ar_comp {A : Type u} [PartialOrder A] (G : nerve A ⟶ D) {a b c : A} (h : a ≤ b)
    (k : b ≤ c) : ar G h ≫ ar G k = ar G (h.trans k) := by
  let τ : Fin 3 →o A := ⟨![a, b, c], by
    intro i j hij
    have := h.trans k
    fin_cases i <;> fin_cases j <;> simp_all⟩
  refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
    (SSet.yonedaEquiv (nerveOrderHom τ ≫ G)) ?_ ?_ ?_) <;>
  · rw [← stdSimplex.yonedaEquiv_δ_comp, δ_nerveOrderHom_assoc]
    refine congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ G)) (nerve_hom_ext_of_vertices fun x ↦ ?_)
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl

private theorem ar_refl {A : Type u} [PartialOrder A] (G : nerve A ⟶ D) (a : A) :
    ar G (le_refl a) = 𝟙 _ := by
  have h : ed G (le_refl a) = Edge.id (pt G a) := by
    ext
    change SSet.yonedaEquiv _ = D.σ 0 (SSet.yonedaEquiv _)
    rw [← stdSimplex.yonedaEquiv_σ_comp, ← Category.assoc]
    exact congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ G)) (nerve_hom_ext_of_vertices fun x ↦ by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases i <;> rfl)
  rw [ar, h, HomotopyCategory.homMk_id]

private theorem ar_nerveMap {A B : Type u} [PartialOrder A] [PartialOrder B] (g : A →o B)
    (G : nerve B ⟶ D)
    {a b : A} (h : a ≤ b) :
    ar (nerveMap g.monotone.functor ≫ G) h = ar G (g.monotone h) := by
  refine congrArg homMk (Edge.ext ?_)
  change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
  rw [nerveLEEdge_nerveMap_assoc]

private theorem ar_nerveSubsetMap {J : Type u} [PartialOrder J] {S T : Set J} (h : S ⊆ T)
    (G : nerve T ⟶ D) {a b : S} (hab : a ≤ b) :
    ar (nerveSubsetMap h ≫ G) hab =
      ar G (show (⟨a.val, h a.property⟩ : T) ≤ ⟨b.val, h b.property⟩ from hab) :=
  ar_nerveMap ⟨Set.inclusion h, fun _ _ e ↦ e⟩ G hab

private theorem ar_nerveSubsetInclusion {J : Type u} [PartialOrder J] (S : Set J)
    (G : nerve J ⟶ D) {a b : S} (hab : a ≤ b) :
    ar (nerveSubsetInclusion S ≫ G) hab = ar G (show a.val ≤ b.val from hab) :=
  ar_nerveMap ⟨Subtype.val, fun _ _ e ↦ e⟩ G hab

private theorem pt_nerveSubsetMap {J : Type u} [PartialOrder J] {S T : Set J} (h : S ⊆ T)
    (G : nerve T ⟶ D) (a : S) : pt (nerveSubsetMap h ≫ G) a = pt G ⟨a.val, h a.property⟩ :=
  rfl

private theorem pt_eq_of_ne_top {A : Type u} [LinearOrder A] [OrderTop A] {F₁ F₂ : nerve A ⟶ D}
    (h : nerveSubsetInclusion (CofinalLinearOrderGluing.belowTop A) ≫ F₂ =
      nerveSubsetInclusion (CofinalLinearOrderGluing.belowTop A) ≫ F₁) {a : A} (ha : a ≠ ⊤) :
    pt F₂ a = pt F₁ a := by
  have h' := congrArg
    (fun G : nerve (CofinalLinearOrderGluing.belowTop A) ⟶ D ↦ pt G ⟨a, ha⟩) h
  exact h'

/-! ### The morphisms of the homotopy category given by a class of arrows -/

private theorem homMk_eq_of_edge_eq {a b a' b' : D _⦋0⦌} (e : Edge a b) (e' : Edge a' b')
    (h : e.edge = e'.edge) :
    homMk e = eqToHom (by rw [← e.src_eq, h, e'.src_eq]) ≫ homMk e' ≫
      eqToHom (by rw [← e.tgt_eq, h, e'.tgt_eq]) := by
  obtain rfl : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  obtain rfl : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  obtain rfl : e = e' := Edge.ext h
  simp

private theorem exists_edge [D.Quasicategory] {x y : D _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : ∃ e : Edge x y, homMk e = f :=
  exists_edge_of_homotopyCategory_hom f

/-- The classes in the homotopy category of the arrows in `S`. -/
private def Cls (S : Set ((Δ[1] : SSet.{u}) ⟶ D)) {x y : D _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : Prop :=
  ∃ e : Edge x y, SSet.yonedaEquiv.symm e.edge ∈ S ∧ homMk e = f

section Cls

variable [D.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ D)}

private theorem Cls.of_isIso (hS : IsSaturated.{u, w} S) {x y : D _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) [IsIso f] : Cls S f := by
  obtain ⟨e, rfl⟩ := exists_edge f
  refine ⟨e, hS.equivalence ?_, rfl⟩
  exact isIso_homMk_of_edge_eq e _ (Equiv.apply_symm_apply _ _).symm ‹_›

private theorem mem_of_triangle (hS : IsSaturated.{u, w} S) {x y z : D _⦋0⦌}
    {e : Edge x y} {d : Edge y z}
    {c : Edge x z} (he : SSet.yonedaEquiv.symm e.edge ∈ S) (hd : SSet.yonedaEquiv.symm d.edge ∈ S)
    (h : homMk e ≫ homMk d = homMk c) : SSet.yonedaEquiv.symm c.edge ∈ S := by
  obtain ⟨σ⟩ := compStruct_of_homMk_comp_eq h
  have := hS.comp (SSet.yonedaEquiv.symm σ.simplex) (by
    rwa [Edge.CompStruct.δ_two_yonedaEquiv_symm]) (by
    rwa [Edge.CompStruct.δ_zero_yonedaEquiv_symm])
  rwa [Edge.CompStruct.δ_one_yonedaEquiv_symm] at this

private theorem Cls.comp (hS : IsSaturated.{u, w} S) {x y z : D _⦋0⦌}
    {f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y}
    {g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z}
    (hf : Cls S f) (hg : Cls S g) : Cls S (f ≫ g) := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  obtain ⟨c, hc⟩ := exists_edge (homMk e ≫ homMk d)
  exact ⟨c, mem_of_triangle hS he hd hc.symm, hc⟩

/-- Membership in a saturated class depends only on the class in the homotopy category. -/
private theorem Cls.mem (hS : IsSaturated.{u, w} S) {x y : D _⦋0⦌} {e : Edge x y}
    (h : Cls S (homMk e)) :
    SSet.yonedaEquiv.symm e.edge ∈ S := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨i, hi, hi'⟩ := Cls.of_isIso hS (𝟙 (HomotopyCategory.mk y))
  exact mem_of_triangle hS hd hi (by rw [hi', Category.comp_id, h])

/-! ### Attaching one arrow -/

private theorem small_horn (n : ℕ) (i : Fin (n + 1)) :
    FunctorToTypes.Small.{w} (Λ[n, i] : SSet.{u}) := fun d ↦ by
  have : Finite ((Δ[n] : SSet.{u}).obj d) := Finite.of_injective _ stdSimplex.objEquiv.injective
  have : Finite ((Λ[n, i] : SSet.{u}).obj d) := Finite.of_injective _ Subtype.val_injective
  infer_instance

private theorem exists_attach (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} D)
    {a b x : D _⦋0⦌} (t : Edge a b) (ht : SSet.yonedaEquiv.symm t.edge ∈ S)
    (u : HomotopyCategory.mk a ⟶ HomotopyCategory.mk x) :
    ∃ (y : D _⦋0⦌) (e : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
      (v : HomotopyCategory.mk b ⟶ HomotopyCategory.mk y), Cls S e ∧ homMk t ≫ v = u ≫ e := by
  obtain ⟨u, rfl⟩ := exists_edge u
  let d : (Λ[2, 0] : SSet.{u}) ⟶ D := SSet.horn₂₀.isPushout.desc
    (SSet.yonedaEquiv.symm t.edge) (SSet.yonedaEquiv.symm u.edge) (by
      rw [t.δ_one_yonedaEquiv_symm, u.δ_one_yonedaEquiv_symm])
  have := small_horn.{u, w} 2 0
  obtain ⟨c, hcd, hc⟩ := hC d
  let P : nerve SquarePoset.{u} ⟶ D := squareIsoNerve.inv ≫ horn20RightConeIsoSquare.inv ≫ c
  let s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D :=
    curry (horn20RightConeIsoSquare.inv ≫ c)
  have hs : arrowCoherentPushoutSquare s = c := by
    rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq, uncurry_curry]
    have := congrArg (· ≫ horn20RightConeIsoSquare.inv ≫ c) arrowCoherentPushoutShape.{u}
    simp only [Category.assoc] at this
    exact this.trans (Iso.hom_inv_id_assoc horn20RightConeIsoSquare c)
  have h₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ≤ ⟨(1, 0)⟩ := ⟨by decide, by decide⟩
  have h₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ≤ ⟨(0, 1)⟩ := ⟨by decide, by decide⟩
  have h₃ : (⟨(1, 0)⟩ : SquarePoset.{u}) ≤ ⟨(1, 1)⟩ := ⟨by decide, by decide⟩
  have h₄ : (⟨(0, 1)⟩ : SquarePoset.{u}) ≤ ⟨(1, 1)⟩ := ⟨by decide, by decide⟩
  have hP (e : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) : e ≫ d =
      (e ≫ simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom) ≫ P := by
    simp only [P, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← hcd]
    exact congrArg (fun k ↦ e ≫ simplicialJoinInl _ Δ[0] ≫ k)
      (Iso.hom_inv_id_assoc horn20RightConeIsoSquare c).symm
  have ht' : nerveLEEdge h₁ ≫ P = SSet.yonedaEquiv.symm t.edge := by
    rw [← SSet.horn₂₀.isPushout.inl_desc (SSet.yonedaEquiv.symm t.edge)
      (SSet.yonedaEquiv.symm u.edge) (by rw [t.δ_one_yonedaEquiv_symm, u.δ_one_yonedaEquiv_symm])]
    refine Eq.trans ?_ (hP _).symm
    rw [horn20RightConeIsoSquare_hom_inl]
    congr 1
    refine nerve_hom_ext_of_vertices fun x ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl
  have hu' : nerveLEEdge h₂ ≫ P = SSet.yonedaEquiv.symm u.edge := by
    rw [← SSet.horn₂₀.isPushout.inr_desc (SSet.yonedaEquiv.symm t.edge)
      (SSet.yonedaEquiv.symm u.edge) (by rw [t.δ_one_yonedaEquiv_symm, u.δ_one_yonedaEquiv_symm])]
    refine Eq.trans ?_ (hP _).symm
    rw [horn20RightConeIsoSquare_hom_inl]
    congr 1
    refine nerve_hom_ext_of_vertices fun x ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl
  have hsv (i : Fin 2) : edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        squareIsoNerve.hom) ≫ P := by
    rw [uncurry_edgeOfArrowVertex]
    simp only [P, Category.assoc, Iso.hom_inv_id_assoc]
  have hs₀ : edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      nerveLEEdge h₁ ≫ P := by
    rw [hsv]
    congr 1
    refine nerve_hom_ext_of_vertices fun x ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl
  have hs₁ : edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
      nerveLEEdge h₄ ≫ P := by
    rw [hsv]
    congr 1
    refine nerve_hom_ext_of_vertices fun x ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl
  have hmem := hS.pushout (hs ▸ hc) (hs₀ ▸ ht' ▸ ht)
  rw [hs₁] at hmem
  have e₁ : t.edge = (ed P h₁).edge :=
    SSet.yonedaEquiv.symm.injective (ht'.symm.trans (symm_ed ..).symm)
  have e₂ : u.edge = (ed P h₂).edge :=
    SSet.yonedaEquiv.symm.injective (hu'.symm.trans (symm_ed ..).symm)
  have hx : x = pt P ⟨(0, 1)⟩ := by rw [← u.tgt_eq, e₂, (ed P h₂).tgt_eq]
  have hb : b = pt P ⟨(1, 0)⟩ := by rw [← t.tgt_eq, e₁, (ed P h₁).tgt_eq]
  refine ⟨pt P ⟨(1, 1)⟩, eqToHom (by rw [hx]) ≫ ar P h₄, eqToHom (by rw [hb]) ≫ ar P h₃,
    Cls.comp hS (Cls.of_isIso hS _) ⟨ed P h₄, by rwa [symm_ed], rfl⟩, ?_⟩
  rw [homMk_eq_of_edge_eq t _ e₁, homMk_eq_of_edge_eq u _ e₂]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  change _ ≫ ar P h₁ ≫ ar P h₃ = _ ≫ ar P h₂ ≫ ar P h₄
  rw [ar_comp, ar_comp]

/-! ### Transfinite composition with prescribed steps -/

omit [D.Quasicategory] in
private theorem ar_isIso_of_eq {A : Type u} [PartialOrder A] (G : nerve A ⟶ D) {a b : A} (h : a ≤ b)
    (e : a = b) : IsIso (ar G h) := by
  subst e
  rw [ar_refl]
  infer_instance

private theorem small_nerve (A : Type u) [PartialOrder A] [Small.{w} A] :
    FunctorToTypes.Small.{w} (nerve A) := fun d ↦
  small_of_injective (f := fun (x : (nerve A).obj d) i ↦ x.obj i)
    fun a b h ↦ ComposableArrows.ext (congrFun h) (by subsingleton)

/-- A colimit cone on a diagram indexed by a linearly ordered set with least element, all of whose
arrows out of the least element belong to `S`. -/
private theorem exists_cone (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} D)
    {A : Type u} [LinearOrder A] [OrderBot A] [Small.{w} A] (F : nerve A ⟶ D)
    (hF : ∀ a : A, Cls S (ar F (bot_le : ⊥ ≤ a))) :
    ∃ G : nerve (WithTop A) ⟶ D, nerveMap (withTopCoe A).monotone.functor ≫ G = F ∧
      IsColimitDiagram ((nerveWithTopIso A).hom ≫ G) ∧
      Cls S (ar G (le_top : ((⊥ : A) : WithTop A) ≤ ⊤)) := by
  have := small_nerve.{u, w} A
  obtain ⟨c, hcF, hc⟩ := hC F
  let G : nerve (WithTop A) ⟶ D := (nerveWithTopIso A).inv ≫ c
  have hκ : (nerveWithTopIso A).hom ≫ G = c := Iso.hom_inv_id_assoc _ _
  have hGF : nerveMap (withTopCoe A).monotone.functor ≫ G = F := by
    rw [← inl_nerveWithTopIso, Category.assoc, hκ, hcF]
  refine ⟨G, hGF, hκ ▸ hc, ed G le_top, ?_, rfl⟩
  rw [symm_ed]
  refine hS.nerveLEEdge_bot_top_mem G (hκ ▸ hc) fun a ↦ ?_
  have h := (hF a).mem hS
  rw [symm_ed, ← hGF, nerveLEEdge_nerveMap_assoc] at h
  exact h

private theorem exists_cone_Iic (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} D)
    {J : Type u} [LinearOrder J] [OrderBot J] [Small.{w} J] (j : J) (hj : ⊥ < j)
    (F : nerve (Set.Iio j) ⟶ D)
    (hF : ∀ i : Set.Iio j, Cls S (ar F (show (⟨⊥, hj⟩ : Set.Iio j) ≤ i from
      bot_le (a := i.val)))) :
    ∃ F' : nerve (Set.Iic j) ⟶ D, nerveSubsetMap Set.Iio_subset_Iic_self ≫ F' = F ∧
        Cls S (ar F' (le_top : (⟨⊥, bot_le⟩ : Set.Iic j) ≤ ⊤)) := by
  let : OrderBot (Set.Iio j) := { bot := ⟨⊥, hj⟩, bot_le := fun i ↦ bot_le (a := i.val) }
  obtain ⟨G, hGF, _, hgood⟩ := exists_cone hS hC F hF
  let r : Set.Iic j →o WithTop (Set.Iio j) :=
    ⟨fun i ↦ if h : i.val < j then ((⟨i.val, h⟩ : Set.Iio j) : WithTop (Set.Iio j)) else ⊤, by
      intro a b hab
      dsimp only
      split_ifs with h₁ h₂ h₂
      · exact WithTop.coe_le_coe.2 hab
      · exact le_top
      · exact (h₁ (lt_of_le_of_lt hab h₂)).elim
      · exact le_rfl⟩
  refine ⟨nerveMap r.monotone.functor ≫ G, ?_, ?_⟩
  · rw [← hGF, ← Category.assoc]
    congr 1
    exact nerve_hom_ext_of_vertices fun x ↦ dite_eq_left_of_eq_true (eq_true (x.obj 0).property)
  · rw [ar_nerveMap]
    have h₁ : r ⟨⊥, bot_le⟩ = ((⊥ : Set.Iio j) : WithTop (Set.Iio j)) :=
      dite_eq_left_of_eq_true (eq_true hj)
    have h₂ : r ⊤ = ⊤ := dite_eq_right_of_eq_false (eq_false (lt_irrefl j))
    have aux (a b : WithTop (Set.Iio j)) (ha : a = ((⊥ : Set.Iio j) : WithTop (Set.Iio j)))
        (hb : b = ⊤) (hab : a ≤ b) : Cls S (ar G hab) := by
      subst ha hb
      exact hgood
    exact aux _ _ h₁ h₂ _

omit [D.Quasicategory] in
private theorem homMk_comp_of_triangle {a b c a' c' : D _⦋0⦌} (e : Edge a b) (d : Edge b c)
    (f : Edge a' c') (ha : a' = a) (hc : c' = c) (σ : (Δ[2] : SSet.{u}) ⟶ D)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm d.edge)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm f.edge) :
    homMk f = eqToHom (by rw [ha]) ≫ homMk e ≫ homMk d ≫ eqToHom (by rw [hc]) := by
  subst ha hc
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_)).symm
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]

/-- A step of the transfinite construction. -/
private abbrev Step (J : Type u) (x₀ : D _⦋0⦌) : Type u :=
  ∀ (_ : J) (x : D _⦋0⦌) (_ : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x)
    (y : D _⦋0⦌) (_ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y), Prop

/-- The conditions on the diagrams on `{i | i ≤ j}` in the transfinite construction. -/
private def Good (S : Set ((Δ[1] : SSet.{u}) ⟶ D)) {J : Type u} [LinearOrder J] [OrderBot J]
    (x₀ : D _⦋0⦌)
    (Q : Step J x₀)
    (j : J) (F : nerve (Set.Iic j) ⟶ D) : Prop :=
  ∃ e : x₀ = pt F ⟨⊥, bot_le⟩, Cls S (ar F (le_top : (⟨⊥, bot_le⟩ : Set.Iic j) ≤ ⊤)) ∧
    ∀ hj : ⊥ < j, ∃ (x : D _⦋0⦌) (g : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x)
      (h : HomotopyCategory.mk x ⟶ HomotopyCategory.mk (pt F ⊤))
      (k : ∀ i : J, ∀ hi : i < j, HomotopyCategory.mk (pt F ⟨i, hi.le⟩) ⟶ HomotopyCategory.mk x),
      Q j x g _ h ∧ (∀ i hi, k i hi ≫ h = ar F le_top) ∧ eqToHom (by rw [← e]) ≫ k ⊥ hj = g

private theorem exists_good_extension (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} D)
    {J : Type u} [LinearOrder J] [OrderBot J] [Small.{w} J] (x₀ : D _⦋0⦌)
    (Q : Step J x₀)
    (step : ∀ j x g, Cls S g → ∃ y h, Cls S h ∧ Q j x g y h) (j : J)
    (F : nerve (Set.Iio j) ⟶ D)
    (hF : ∀ i (hi : i < j), Good S x₀ Q i (nerveSubsetMap
        (show Set.Iic i ⊆ Set.Iio j from fun _ hk ↦ lt_of_le_of_lt hk hi) ≫ F)) :
    ∃ F' : nerve (Set.Iic j) ⟶ D,
      nerveSubsetMap Set.Iio_subset_Iic_self ≫ F' = F ∧ Good S x₀ Q j F' := by
  obtain rfl | hj := eq_bot_or_bot_lt j
  · refine ⟨SSet.const x₀, ?_, ?_, ?_, fun h ↦ (lt_irrefl _ h).elim⟩
    · apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      exact (not_lt_bot (x.obj 0).property).elim
    · rw [pt, SSet.comp_const, SSet.yonedaEquiv_const]
    · have := ar_isIso_of_eq (SSet.const x₀ : nerve (Set.Iic (⊥ : J)) ⟶ D)
        (le_top : (⟨⊥, bot_le⟩ : Set.Iic (⊥ : J)) ≤ ⊤) rfl
      exact Cls.of_isIso hS _
  · obtain ⟨F₁, hF₁, hcls⟩ := exists_cone_Iic hS hC j hj F fun i ↦ by
      have h := (hF i.val i.property).2.1
      rwa [ar_nerveSubsetMap] at h
    have hbot : x₀ = pt F₁ ⟨⊥, bot_le⟩ := by
      obtain ⟨e, -⟩ := hF ⊥ hj
      rw [e, ← hF₁, pt_nerveSubsetMap, pt_nerveSubsetMap]
    obtain ⟨y, h, hh, hQ⟩ := step j (pt F₁ ⊤) (eqToHom (by rw [hbot]) ≫ ar F₁ le_top)
      ((Cls.of_isIso hS _).comp hS hcls)
    obtain ⟨d, rfl⟩ := exists_edge h
    obtain ⟨F₂, h₂, h₂top, h₂σ⟩ := exists_nerve_hom_comp_edge F₁ (SSet.yonedaEquiv.symm d.edge)
      (by rw [d.δ_one_yonedaEquiv_symm]; exact Equiv.symm_apply_apply _ _)
    have hy : y = pt F₂ ⊤ := by
      rw [pt, h₂top, d.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
    have transport {y'} (e : y = y') (h : _) (hQ : Q j (pt F₁ ⊤)
        (eqToHom (by rw [hbot]) ≫ ar F₁ le_top) y h) : Q j (pt F₁ ⊤)
          (eqToHom (by rw [hbot]) ≫ ar F₁ le_top) y' (h ≫ eqToHom (by rw [e])) := by
      subst e
      rwa [eqToHom_refl, Category.comp_id]
    have hne {i : J} (hi : i < j) : (⟨i, hi.le⟩ : Set.Iic j) ≠ ⊤ :=
      fun h ↦ hi.ne (congrArg Subtype.val h)
    have hpt {i : J} (hi : i < j) : pt F₂ ⟨i, hi.le⟩ = pt F₁ ⟨i, hi.le⟩ :=
      pt_eq_of_ne_top h₂ (hne hi)
    have htri {i : J} (hi : i < j) : ar F₂ (le_top : (⟨i, hi.le⟩ : Set.Iic j) ≤ ⊤) =
        eqToHom (by rw [hpt hi]) ≫ ar F₁ le_top ≫ homMk d ≫ eqToHom (by rw [hy]) := by
      obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := h₂σ _ (hne hi)
      exact homMk_comp_of_triangle (ed F₁ le_top) d (ed F₂ le_top) (hpt hi) hy.symm σ
        (hσ₂.trans (symm_ed _ _).symm) hσ₀ (hσ₁.trans (symm_ed _ _).symm)
    refine ⟨F₂, ?_, hbot.trans (hpt hj).symm, ?_, fun _ ↦ ⟨pt F₁ ⊤,
      eqToHom (by rw [hbot]) ≫ ar F₁ le_top, homMk d ≫ eqToHom (by rw [hy]),
      fun i hi ↦ eqToHom (by rw [hpt hi]) ≫ ar F₁ (le_top : (⟨i, hi.le⟩ : Set.Iic j) ≤ ⊤),
      ?_, fun i hi ↦ ?_,
      eqToHom_trans_assoc _ _ _⟩⟩
    · let m : Set.Iio j →o CofinalLinearOrderGluing.belowTop (Set.Iic j) :=
        ⟨fun i ↦ ⟨⟨i.val, i.property.le⟩, hne i.property⟩, fun _ _ h ↦ h⟩
      have e : nerveSubsetMap Set.Iio_subset_Iic_self = nerveMap m.monotone.functor ≫
          nerveSubsetInclusion (CofinalLinearOrderGluing.belowTop (Set.Iic j)) :=
        nerve_hom_ext_of_vertices fun _ ↦ rfl
      rw [e, Category.assoc, h₂, ← Category.assoc, ← e, hF₁]
    · rw [htri hj]
      exact (Cls.of_isIso hS _).comp hS (hcls.comp hS (hh.comp hS (Cls.of_isIso hS _)))
    · exact transport hy _ hQ
    · rw [htri hi]
      simp only [Category.assoc]

/-- **Transfinite composition with prescribed steps.** -/
private theorem exists_transfinite (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} D)
    {J : Type u} [LinearOrder J] [WellFoundedLT J] [OrderBot J] [Small.{w} J] (x₀ : D _⦋0⦌)
    (Q : Step J x₀) (step : ∀ j x g, Cls S g → ∃ y h, Cls S h ∧ Q j x g y h) :
    ∃ (G : nerve (WithTop J) ⟶ D)
      (c : ∀ j : WithTop J, HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk (pt G j)),
      IsColimitDiagram ((nerveWithTopIso J).hom ≫ G) ∧ (∀ j, Cls S (c j)) ∧
      (∀ i j (h : i ≤ j), c i ≫ ar G h = c j) ∧
      ∀ j : J, ∀ hj : ⊥ < j, ∃ (x : D _⦋0⦌) (g : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x)
        (h : HomotopyCategory.mk x ⟶ HomotopyCategory.mk (pt G j))
        (k : ∀ i : J, ∀ _ : i < j, HomotopyCategory.mk (pt G i) ⟶ HomotopyCategory.mk x),
        Q j x g _ h ∧ (∀ i hi, k i hi ≫ h = ar G (WithTop.coe_le_coe.2 hi.le)) ∧
          c (⊥ : J) ≫ k ⊥ hj = g := by
  obtain ⟨F, hF⟩ := exists_nerve_hom_of_forall_exists_extension (J := J) (Good S x₀ Q)
    (exists_good_extension hS hC x₀ Q step)
  have hcls (j : J) : Cls S (ar F (bot_le : ⊥ ≤ j)) := by
    have h := (hF j).2.1
    rwa [ar_nerveSubsetInclusion] at h
  obtain ⟨G, rfl, hG, htop⟩ := exists_cone hS hC F hcls
  have e : x₀ = pt G ((⊥ : J) : WithTop J) := (hF ⊥).1
  have hb (j : WithTop J) : ((⊥ : J) : WithTop J) ≤ j := bot_le
  refine ⟨G, fun j ↦ eqToHom (by rw [e]) ≫ ar G (hb j), hG, fun j ↦ ?_, fun i j h ↦ ?_,
    fun j hj ↦ ?_⟩
  · refine (Cls.of_isIso hS _).comp hS ?_
    induction j using WithTop.recTopCoe with
    | top => exact htop
    | coe j =>
      have := hcls j
      rwa [ar_nerveMap] at this
  · rw [Category.assoc, ar_comp]
  · obtain ⟨x, g, h, k, hQ, hk, hg⟩ := (hF j).2.2 hj
    refine ⟨x, g, h, k, hQ, fun i hi ↦ ?_, ?_⟩
    · have h := hk i hi
      rw [ar_nerveSubsetInclusion, ar_nerveMap] at h
      exact h
    · rw [← hg]
      have h₀ : eqToHom (congrArg HomotopyCategory.mk e) ≫ ar G (hb ((⊥ : J) : WithTop J)) =
          eqToHom (congrArg HomotopyCategory.mk e) := by
        rw [ar_refl, Category.comp_id]
      exact congrArg (· ≫ k ⊥ hj) h₀

/-- A small family of arrows of `S` can be attached to an object at the same time. -/
private theorem exists_attach_family (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} D)
    {ι : Type u} [Small.{w} ι] {a b : ι → D _⦋0⦌} (t : ∀ i, Edge (a i) (b i))
    (ht : ∀ i, SSet.yonedaEquiv.symm (t i).edge ∈ S) {x : D _⦋0⦌}
    (u : ∀ i, HomotopyCategory.mk (a i) ⟶ HomotopyCategory.mk x) :
    ∃ (y : D _⦋0⦌) (e : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y), Cls S e ∧
      ∀ i, ∃ v, homMk (t i) ≫ v = u i ≫ e := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have : WellFoundedLT ι := (WellOrderingRel.isWellOrder (α := ι)).wf
  have : Small.{w} (WithBot ι) := small_map (Equiv.optionEquivSumPUnit.{0} ι)
  obtain ⟨G, c, -, hcls, hc, hQ⟩ := exists_transfinite hS hC (J := WithBot ι) x
    (fun j z g y h ↦ ∀ i : ι, j = i → ∃ v, homMk (t i) ≫ v = (u i ≫ g) ≫ h) (by
      intro j z g hg
      induction j using WithBot.recBotCoe with
      | bot => exact ⟨z, 𝟙 _, Cls.of_isIso hS _, fun i hi ↦ (WithBot.bot_ne_coe hi).elim⟩
      | coe i =>
        obtain ⟨y, e, v, he, hv⟩ := exists_attach hS hC (t i) (ht i) (u i ≫ g)
        refine ⟨y, e, he, fun i' hi ↦ ?_⟩
        obtain rfl := WithBot.coe_injective hi
        exact ⟨v, hv⟩)
  refine ⟨_, c ⊤, hcls ⊤, fun i ↦ ?_⟩
  obtain ⟨z, g, h, k, hv, hk, hg⟩ := hQ i (WithBot.bot_lt_coe i)
  obtain ⟨v, hv⟩ := hv i rfl
  have h₁ : ((i : WithBot ι) : WithTop (WithBot ι)) ≤ ⊤ := le_top
  refine ⟨v ≫ ar G h₁, ?_⟩
  rw [← Category.assoc, hv, ← hg, ← hc _ _ h₁, ← hc _ _ (WithTop.coe_le_coe.2
    (WithBot.bot_lt_coe i).le), ← hk ⊥ (WithBot.bot_lt_coe i)]
  simp only [Category.assoc]

private theorem exists_attach_all (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} D)
    (hsmall : ∀ x y : D _⦋0⦌, Small.{w} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y))
    {ι : Type u} [Small.{w} ι] {a b : ι → D _⦋0⦌} (t : ∀ i, Edge (a i) (b i))
    (ht : ∀ i, SSet.yonedaEquiv.symm (t i).edge ∈ S) (x : D _⦋0⦌) :
    ∃ (y : D _⦋0⦌) (e : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y), Cls S e ∧
      ∀ i (u : HomotopyCategory.mk (a i) ⟶ HomotopyCategory.mk x),
        ∃ v, homMk (t i) ≫ v = u ≫ e := by
  obtain ⟨y, e, he, h⟩ := exists_attach_family hS hC
    (ι := Σ i, HomotopyCategory.mk (a i) ⟶ HomotopyCategory.mk x) (fun i ↦ t i.1)
    (fun i ↦ ht i.1) (fun i ↦ i.2)
  exact ⟨y, e, he, fun i u ↦ h ⟨i, u⟩⟩

omit [D.Quasicategory] in
private theorem nerve_edge_ext {A : Type u} [PartialOrder A] {f g : (Δ[1] : SSet.{u}) ⟶ nerve A}
    (h₁ : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g) (h₀ : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) :
    f = g := by
  refine nerve_hom_ext_of_vertices fun x ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp] at h₁
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.const_comp] at h₀
  have h₁' := congrArg SSet.yonedaEquiv h₁
  have h₀' := congrArg SSet.yonedaEquiv h₀
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h₁' h₀'
  fin_cases i
  · exact congrArg (fun y : ComposableArrows A 0 ↦ y.obj 0) h₁'
  · exact congrArg (fun y : ComposableArrows A 0 ↦ y.obj 0) h₀'

set_option backward.isDefEq.respectTransparency false in
omit [D.Quasicategory] in
private theorem coneLeg_eq {J : Type u} [LinearOrder J] (G : nerve (WithTop J) ⟶ D) (j : J) :
    (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (nerveLEVertex j) ≫
      (nerveWithTopIso J).hom ≫ G = nerveLEEdge (le_top : (j : WithTop J) ≤ ⊤) ≫ G := by
  let f : (Δ[1] : SSet.{u}) ⟶ nerve (WithTop J) := (simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (nerveLEVertex j) ≫ (nerveWithTopIso J).hom
  have hf : f = nerveLEEdge (le_top : (j : WithTop J) ≤ ⊤) := by
    have h₁ : stdSimplex.δ 1 ≫ f = nerveLEVertex (j : WithTop J) := by
      have h : stdSimplex.δ 1 ≫ (simplicialJoinStdIso.{u} 0 0).inv = simplicialJoinInl _ _ := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
      have h' := simplicialRightConeDiagram.naturality (nerveLEVertex.{u} j)
      calc
        _ = (simplicialJoinInl _ _ ≫ simplicialRightConeFunctor.map (nerveLEVertex j)) ≫
            (nerveWithTopIso J).hom :=
          congrArg (· ≫ simplicialRightConeFunctor.map (nerveLEVertex j) ≫
            (nerveWithTopIso J).hom) h
        _ = nerveLEVertex j ≫ simplicialRightConeDiagram.app (nerve J) ≫
            (nerveWithTopIso J).hom := by
          rw [← Category.assoc]
          exact congrArg (· ≫ (nerveWithTopIso J).hom) h'.symm
        _ = _ := by rw [inl_nerveWithTopIso, nerveLEVertex_nerveMap]; rfl
    have h₀ : stdSimplex.δ 0 ≫ f = nerveLEVertex (⊤ : WithTop J) := by
      have h : stdSimplex.δ 0 ≫ (simplicialJoinStdIso.{u} 0 0).inv = simplicialJoinInr _ _ := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
      have h' := simplicialRightConePoint.naturality (nerveLEVertex.{u} j)
      calc
        _ = (simplicialJoinInr _ _ ≫ simplicialRightConeFunctor.map (nerveLEVertex j)) ≫
            (nerveWithTopIso J).hom :=
          congrArg (· ≫ simplicialRightConeFunctor.map (nerveLEVertex j) ≫
            (nerveWithTopIso J).hom) h
        _ = simplicialRightConePoint.app (nerve J) ≫ (nerveWithTopIso J).hom :=
          congrArg (· ≫ (nerveWithTopIso J).hom) (h'.symm.trans (Category.id_comp _))
        _ = _ := inr_nerveWithTopIso J
    exact nerve_edge_ext (h₁.trans (δ_one_nerveLEEdge _).symm)
      (h₀.trans (δ_zero_nerveLEEdge _).symm)
  exact congrArg (· ≫ G) hf

end Cls

end SaturatedAbsorption

set_option backward.isDefEq.respectTransparency false in
open SaturatedAbsorption in
/-- **The small object argument for a saturated class.** Let `S` be a saturated class of arrows in a
quasicategory with small colimits and small morphism sets in the homotopy category, and let `t` be a
small family of arrows in `S` with `κ`-compact sources. Every object `x` has an arrow in `S` to an
object `y` such that every map from the source of `t i` to `y` extends along `t i` up to
homotopy. -/
theorem IsSaturated.exists_edge_forall_exists_extension [D.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ D)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} D)
    (hsmall : ∀ x y : D _⦋0⦌, Small.{w} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y))
    {κ : Cardinal.{v}} {J : Type u} [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
    [Small.{w} J] (hJ : IsKappaFiltered (nerve J) κ)
    {ι : Type u} [Small.{w} ι] {a b : ι → D _⦋0⦌} (t : ∀ i, Edge (a i) (b i))
    (ht : ∀ i, SSet.yonedaEquiv.symm (t i).edge ∈ S)
    (ha : ∀ i, IsKappaCompactObject.{u, v, w} κ (a i)) (x : D _⦋0⦌) :
    ∃ (y : D _⦋0⦌) (e : Edge x y), SSet.yonedaEquiv.symm e.edge ∈ S ∧
      ∀ i (u : HomotopyCategory.mk (a i) ⟶ HomotopyCategory.mk y),
        ∃ v, homMk (t i) ≫ v = u := by
  let : OrderBot J := WellFoundedLT.toOrderBot J
  obtain ⟨G, c, hG, hcls, hc, hQ⟩ := exists_transfinite hS hC (J := J) x
    (fun _ z _ y h ↦ ∀ i (u : HomotopyCategory.mk (a i) ⟶ HomotopyCategory.mk z),
      ∃ v, homMk (t i) ≫ v = u ≫ h) fun _ z _ _ ↦ exists_attach_all hS hC hsmall t ht z
  obtain ⟨e, he, -⟩ := hcls ⊤
  refine ⟨_, e, he, fun i u ↦ ?_⟩
  obtain ⟨u, rfl⟩ := exists_edge u
  have := small_nerve.{u, w} J
  obtain ⟨k, T, hT₀, hT₁⟩ := (ha i).exists_triangle_along_filteredConeLeg hJ _ hG
    (y := pt G ⊤) (by
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [inr_nerveWithTopIso, pt, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]) u
  obtain ⟨j, hk⟩ : ∃ j, SSet.const k = nerveLEVertex j :=
    ⟨k.obj 0, by rw [nerveLEVertex_eq_const]; exact congrArg _ (ComposableArrows.ext₀ rfl)⟩
  replace hT₀ : stdSimplex.δ 0 ≫ T = nerveLEEdge (le_top : (j : WithTop J) ≤ ⊤) ≫ G := by
    rw [hT₀, ← coneLeg_eq G j, ← hk]
  obtain ⟨j', hj⟩ := exists_gt j
  obtain ⟨z, g, h, l, hv, hl, -⟩ := hQ j' (lt_of_le_of_lt bot_le hj)
  have hle : ((j : J) : WithTop J) ≤ ⊤ := le_top
  have hle' : ((j' : J) : WithTop J) ≤ ⊤ := le_top
  let e₁ : Edge (a i) (pt G j) := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ T))
    (by
      have h : (stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 1 ≫ stdSimplex.δ (1 : Fin 3) :=
        (stdSimplex.δ_comp_δ_self (i := (1 : Fin 2))).symm
      rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% h, hT₁, u.δ_one_yonedaEquiv_symm,
        Equiv.apply_symm_apply])
    (by
      have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 1 ≫ stdSimplex.δ (0 : Fin 3) :=
        stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
      rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% h, hT₀, δ_one_nerveLEEdge_assoc]
      rfl)
  have hu := homMk_comp_of_triangle e₁ (ed G hle) u rfl rfl T (Equiv.symm_apply_apply _ _).symm
    (hT₀.trans (symm_ed _ _).symm) hT₁
  obtain ⟨v, hv⟩ := hv i (homMk e₁ ≫ l j hj)
  refine ⟨v ≫ ar G hle', ?_⟩
  rw [hu, ← Category.assoc, hv, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    Category.assoc, Category.assoc, reassoc_of% (hl j hj), ar_comp]
  rfl

end

end HigherToposTheory
