module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphismPullbacks

/-! HTT 6.3.5.13 (b″), p. 625. Terminal shift and mate orientation
following Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v
namespace HigherToposTheory.ShiftSection
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {Z S C D : SSet.{v}} [S.Quasicategory] {q : Z ⟶ S}

private theorem fiberCart (hq : IsCartesianFibration q)
    {s : C ⟶ Z} {t : C ⟶ Δ[0]} {b : Δ[0] ⟶ S} (hs : IsPullback s t q b)
    {x y : C _⦋0⦌} (ψ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    cartesianMorphisms q ((mapHomotopyCategory s).map ψ) ↔ IsIso ψ := by
  let : InnerFibration q := hq.innerFibration
  let : InnerFibration t := (isCartesianFibration_of_isPullback hs hq).innerFibration
  let : C.Quasicategory := quasicategory_of_innerFibration t
  obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
  rw [mapHomotopyCategory_map_homMk, cartesianMorphisms_homMk_iff, Edge.map_edge,
    ← SSet.yonedaEquiv_symm_comp, ← hq.isCartesianEdge_iff_of_isPullback hs,
    isCartesianEdge_iff_isIso_homMk_of_isTerminal t stdSimplex.isTerminalObj₀]

private def TestsTranspose (q : Z ⟶ S) (s : C ⟶ Z) (t : D ⟶ Z)
    (F : C ⟶ D) (K : C ⊗ Δ[1] ⟶ Z)
    (a : Σ G : D ⟶ C, mapHomotopyCategory F ⊣ mapHomotopyCategory G) : Prop :=
  ∀ (x : C _⦋0⦌) (y : D _⦋0⦌),
    ∃ d : Edge (s.app (op ⦋0⦌) x) (t.app (op ⦋0⦌) (F.app (op ⦋0⦌) x)),
      SSet.yonedaEquiv.symm d.edge = intervalEdge x ≫ K ∧
      ∀ φ : (mapHomotopyCategory F).obj (HomotopyCategory.mk x) ⟶ HomotopyCategory.mk y,
        cartesianMorphisms q (homMk d ≫ (mapHomotopyCategory t).map φ) ↔
          IsIso (a.2.homEquiv _ _ φ)

private theorem cylinderTest (hq : IsCartesianFibration q)
    {M : IntervalCorrespondence C D} [IsIso M.source] [IsIso M.target]
    [M.total.Quasicategory] [InnerFibration M.projection] {F : C ⟶ D} {G : D ⟶ C}
    (A : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion))
    (hA : ∀ x, IsCocartesianEdge M.projection (intervalEdge x ≫ A.hom))
    (J : M.Cylinder (G ≫ M.sourceInclusion) M.targetInclusion)
    (hJ : ∀ y, IsCartesianEdge M.projection (intervalEdge y ≫ J.hom))
    {p : M.total ⟶ Z} {b : Δ[1] ⟶ S} (pb : IsPullback p M.projection q b)
    {s : C ⟶ Z} {t : D ⟶ Z} {K : C ⊗ Δ[1] ⟶ Z}
    {u : C ⟶ Δ[0]} (hs : IsPullback s u q (pt 0 ≫ b))
    (h₀ : M.sourceInclusion ≫ p = s) (h₁ : M.targetInclusion ≫ p = t)
    (hk : A.hom ≫ p = K) :
    TestsTranspose q s t F K ⟨G, homotopyAdjunction A hA J hJ⟩ := by
  subst s t K
  let : InnerFibration q := hq.innerFibration
  intro x y
  refine ⟨(A.edge x).map p, ?_, ?_⟩
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Cylinder.yonedaEquiv_symm_edge,
      Category.assoc]
  intro φ
  let ψ := (homotopyAdjunction A hA J hJ).homEquiv _ _ φ
  have he := congrArg ((mapHomotopyCategory p).map)
    ((homotopyAdjunction_homEquiv_eq_iff A hA J hJ (x := x) (y := y) φ ψ).1 rfl)
  rw [Functor.map_comp, Functor.map_comp, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at he
  have hj : cartesianMorphisms q (homMk ((J.edge y).map p)) := by
    rw [cartesianMorphisms_homMk_iff, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      Cylinder.yonedaEquiv_symm_edge, ← hq.isCartesianEdge_iff_of_isPullback pb]
    exact hJ y
  rw [mapHomotopyCategory_comp_map, he, cartesianMorphisms_comp_iff hj,
    ← mapHomotopyCategory_comp_map]
  exact fiberCart hq hs ψ

variable {b : Δ[1] ⟶ S}
private theorem columnTest (hq : IsBicartesianFibration q)
    {s : C ⟶ Z} {t : C ⟶ Δ[0]} {s' : D ⟶ Z} {t' : D ⟶ Δ[0]}
    (hs : IsPullback s t q (pt 0 ≫ b)) (hs' : IsPullback s' t' q (pt 1 ≫ b))
    (F : C ⟶ D) (K : C ⊗ Δ[1] ⟶ Z)
    (hk : K ≫ q = snd C Δ[1] ≫ b)
    (h₀ : intervalFace C 0 ≫ K = s) (h₁ : intervalFace C 1 ≫ K = F ≫ s')
    (hc : ∀ x : C _⦋0⦌, IsCocartesianEdge q (intervalEdge x ≫ K)) :
    TestsTranspose q s s' F K (columnAdjunction hq hs hs' F K hk h₀ h₁ hc) := by
  let j := (columnEnd 0 hs).choose
  let k := (columnEnd 1 hs').choose
  let M : IntervalCorrespondence C D := ⟨_, pullback.snd q b, j.hom, k.hom,
    SSet.categoricalEquivalences.of_isIso _, SSet.categoricalEquivalences.of_isIso _⟩
  have pb := IsPullback.of_hasPullback q b
  have hm : IsCartesianFibration M.projection := isCartesianFibration_of_isPullback pb hq.1
  let : IsIso M.source := inferInstanceAs (IsIso j.hom)
  let : IsIso M.target := inferInstanceAs (IsIso k.hom)
  let : InnerFibration M.projection := hm.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  unfold columnAdjunction
  refine cylinderTest hq.1 (M := M) _ _ _ _ (p := pullback.fst q b) pb hs ?_ ?_ ?_
  · exact (columnEnd 0 hs).choose_spec
  · exact (columnEnd 1 hs').choose_spec
  · exact pullback.lift_fst K (snd C Δ[1]) hk

end

section
variable {M' M : SSet.{v}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {r : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {r' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight r')

private abbrev inc {N : SSet.{v}} (g : N ⟶ Δ[1]) (i : Fin 2) := pullback.fst g (pt i)

private theorem acrossRow (x : (correspondenceFiber (P ≫ f) 1) _⦋0⦌)
    (y : (correspondenceFiber f 1) _⦋0⦌)
    (ε : (mapHomotopyCategory (correspondenceFiberMap P f 1)).obj (HomotopyCategory.mk x) ⟶
      HomotopyCategory.mk y) :
    ∃ d : Edge (((correspondenceFiberMap P f 0) ≫ inc f 0).app (op ⦋0⦌) (r'.app (op ⦋0⦌) x))
        (((correspondenceFiberMap P f 1) ≫ inc f 1).app (op ⦋0⦌) x),
      SSet.yonedaEquiv.symm d.edge =
        SSet.yonedaEquiv.symm (rightCylinderEdge (P ≫ f) hr'.choose x).edge ≫ P ∧
      (mapHomotopyCategory (inc f 0)).map
        ((correspondenceMate P f hf hf' hr hr').app (HomotopyCategory.mk x) ≫
          (mapHomotopyCategory r).map ε) ≫ homMk (rightCylinderEdge f hr.choose y) =
      homMk d ≫ (mapHomotopyCategory (inc f 1)).map ε := by
  let : InnerFibration f := hf.innerFibration
  let : (correspondenceFiber f 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd f (pt 1))
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom ε
  have hn := rightCylinderEdge_naturality f hr.choose
    (y₁ := (correspondenceFiberMap P f 1).app (op ⦋0⦌) x) (y₂ := y) a
  have hm := correspondenceMate_char P f hf hf' hr hr' x
  let g := (rightCylinderEdge (P ≫ f) hr'.choose x).map P
  refine ⟨Edge.mk g.edge (g.src_eq.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 0)
      (op ⦋0⦌)) _).symm) (g.tgt_eq.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFiberMap_fst P f 1)
      (op ⦋0⦌)) _).symm), ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · rw [← ha, Functor.map_comp, Category.assoc]
    erw [hn, ← Category.assoc, hm]
end

private theorem alongCylinder {A Z : SSet.{v}} {s t : A ⟶ Z}
    (H : Δ[1] ⊗ A ⟶ Z) (h₀ : leftCylinderEndpoint 0 _ ≫ H = s)
    (h₁ : leftCylinderEndpoint 1 _ ≫ H = t)
    {x y : A _⦋0⦌} (a : Edge x y)
    {z w : Z _⦋0⦌} (d : Edge (s.app (op ⦋0⦌) x) z) (d' : Edge (s.app (op ⦋0⦌) y) w)
    (b : Edge z w)
    (hd : SSet.yonedaEquiv.symm d.edge = lift (𝟙 Δ[1]) (SSet.const x) ≫ H)
    (hd' : SSet.yonedaEquiv.symm d'.edge = lift (𝟙 Δ[1]) (SSet.const y) ≫ H)
    (hb : SSet.yonedaEquiv.symm b.edge = SSet.yonedaEquiv.symm a.edge ≫ t) :
    homMk d ≫ homMk b = homMk (a.map s) ≫ homMk d' := by
  let l := SSet.yonedaEquiv.symm a.edge
  have face (i : Fin 2) : leftCylinderEndpoint i Δ[1] ≫ (Δ[1] ◁ l) =
      l ≫ leftCylinderEndpoint i A := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  apply homMk_comp_homMk_eq_of_square (σ := Δ[1] ◁ l ≫ H)
  · have h := stdSimplex.δ_comp_yonedaEquiv_symm a.edge (0 : Fin 2)
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, a.tgt_eq, SSet.yonedaEquiv_symm_zero] at h
    have hy := (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h).trans
      (SSet.yonedaEquiv_const _))
    rw [hd', ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.const_comp, lift_snd]
      exact congrArg (SSet.const (X := Δ[1])) hy
  · have h := stdSimplex.δ_comp_yonedaEquiv_symm a.edge (1 : Fin 2)
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, a.src_eq, SSet.yonedaEquiv_symm_zero] at h
    have hx := (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h).trans
      (SSet.yonedaEquiv_const _))
    rw [hd, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.const_comp, lift_snd]
      exact congrArg (SSet.const (X := Δ[1])) hx
  · change leftCylinderEndpoint 1 _ ≫ _ = _
    rw [← Category.assoc, face, Category.assoc, h₁, hb]
  · change leftCylinderEndpoint 0 _ ≫ _ = _
    rw [← Category.assoc, face, Category.assoc, h₀, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]

private abbrev restrictColumn {A B Z : SSet.{v}} (j : B ⟶ A) (H : Δ[1] ⊗ A ⟶ Z) :=
  lift (snd B Δ[1]) (fst B Δ[1] ≫ j) ≫ H

private theorem restrictColumn_edge {A B Z : SSet.{v}} (j : B ⟶ A) (H : Δ[1] ⊗ A ⟶ Z)
    (x : B _⦋0⦌) :
    intervalEdge x ≫ restrictColumn j H = lift (𝟙 Δ[1]) (SSet.const (j.app _ x)) ≫ H := by
  rw [restrictColumn, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [intervalEdge]

section
variable {M' M Z S : SSet.{v}} [S.Quasicategory] {q : Z ⟶ S}
    (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {r : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {r' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight r')
    (a : ∀ i, Σ G : VerticalRight P f i,
      mapHomotopyCategory (correspondenceFiberMap P f i) ⊣ mapHomotopyCategory G)

private theorem transpose_app (y : (correspondenceFiber f 1) _⦋0⦌) :
    (a 0).2.homEquiv _ _
      ((correspondenceMate P f hf hf' hr hr').app
        ((mapHomotopyCategory (a 1).1).obj (HomotopyCategory.mk y)) ≫
          (mapHomotopyCategory r).map ((a 1).2.counit.app (HomotopyCategory.mk y))) =
    (transportCell P f hf hf' hr hr' (a 0).2 (a 1).2).app (HomotopyCategory.mk y) := by
  apply ((a 0).2.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  exact (mateEquiv_counit (a 1).2 (a 0).2
    (TwoSquare.mk _ _ _ _ (correspondenceMate P f hf hf' hr hr')) (HomotopyCategory.mk y)).symm

private theorem rowCart (hq : IsCartesianFibration q)
    {t : M ⟶ Z} {b : Δ[1] ⟶ S} (pb : IsPullback t f q b)
    (y : (correspondenceFiber f 1) _⦋0⦌) :
    cartesianMorphisms q (homMk ((rightCylinderEdge f hr.choose y).map t)) := by
  let : InnerFibration q := hq.innerFibration
  rw [cartesianMorphisms_homMk_iff, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    ← hq.isCartesianEdge_iff_of_isPullback pb, rightCylinderEdge_yoneda]
  exact hr.choose_spec y

/-- Paste the two column tests along the given cylinder. Both paths end
at the same object, and cancellation uses the chosen lower Cartesian lift. -/
private theorem invertByColumns (hq : IsCartesianFibration q)
    {s : M' ⟶ Z} {t : M ⟶ Z} {b c : Δ[1] ⟶ S}
    (ps : IsPullback s (P ≫ f) q b) (pt' : IsPullback t f q c)
    (H : Δ[1] ⊗ M' ⟶ Z) (h₀ : leftCylinderEndpoint 0 _ ≫ H = s)
    (h₁ : leftCylinderEndpoint 1 _ ≫ H = P ≫ t)
    (ha : ∀ i, TestsTranspose q (inc (P ≫ f) i ≫ s) (inc f i ≫ t)
      (correspondenceFiberMap P f i) (restrictColumn (inc (P ≫ f) i) H) (a i)) :
    IsIso (transportCell P f hf hf' hr hr' (a 0).2 (a 1).2) := by
  let : InnerFibration q := hq.innerFibration
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro Y
  induction Y using HomotopyCategory.rec with
  | mk y =>
    let x := (a 1).1.app (op ⦋0⦌) y
    let ε : (mapHomotopyCategory (correspondenceFiberMap P f 1)).obj (HomotopyCategory.mk x) ⟶
        HomotopyCategory.mk y := (a 1).2.counit.app (HomotopyCategory.mk y)
    obtain ⟨d, hd, htest⟩ := ha 0 (r'.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
    obtain ⟨d', hd', htest'⟩ := ha 1 x y
    rw [restrictColumn_edge] at hd hd'
    have hε := (htest' ε).2 (by
      change IsIso ((a 1).2.homEquiv ((mapHomotopyCategory (a 1).1).obj (HomotopyCategory.mk y))
        (HomotopyCategory.mk y) ((a 1).2.counit.app (HomotopyCategory.mk y)))
      rw [Adjunction.homEquiv_apply, Adjunction.right_triangle_components]
      infer_instance)
    obtain ⟨m, hm, he⟩ := acrossRow P f hf hf' hr hr' x y ε
    have hsq := alongCylinder H h₀ h₁ (rightCylinderEdge (P ≫ f) hr'.choose x)
      d d' (m.map t) hd hd' (by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hm, Category.assoc])
    have he' := congrArg ((mapHomotopyCategory t).map) he
    rw [(mapHomotopyCategory t).map_comp, (mapHomotopyCategory t).map_comp,
      mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at he'
    rw [← transpose_app P f hf hf' hr hr' a y]
    refine (htest ((correspondenceMate P f hf hf' hr hr').app (HomotopyCategory.mk x) ≫
      (mapHomotopyCategory r).map ε)).1 ?_
    apply (cartesianMorphisms_comp_iff (rowCart f hr hq pt' y)).1
    rw [Category.assoc, mapHomotopyCategory_comp_map]
    erw [he', ← Category.assoc, hsq, Category.assoc]
    rw [mapHomotopyCategory_comp_map] at hε
    exact (cartesianMorphisms_comp_iff hε).2 (rowCart (P ≫ f) hr' hq ps x)
end

private theorem isIso_transportCell {Z : SSet.{v}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{v})
    (hq : IsBicartesianFibration q)
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
      let P := transport q e H h
      let f := pullback.snd q (row e 1)
      let hf : IsCartesianFibration f :=
        isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
      let hf' : IsCartesianFibration (P ≫ f) := by
        unfold P f
        rw [transport_proj]
        exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
      let a := verticalAdjunction q e hq H h h₀ hc
      let R := rightTransport f hf
      let R' := rightTransport (P ≫ f) hf'
      let w := transportCell P f hf hf' R.choose_spec R'.choose_spec
        (a 0).2 (a 1).2
      IsIso w := by
  intro P f hf hf' a R R' w
  let : Base.{v}.Quasicategory := @quasicategory_op _
    (inferInstanceAs (nerve (AsSmall.{v} SimplexCategory)).Quasicategory)
  have ps : IsPullback (pullback.fst q (row e 0)) (P ≫ f) q (row e 0) := by
    unfold P f
    rw [transport_proj]
    exact IsPullback.of_hasPullback _ _
  refine invertByColumns P f hf hf' R.choose_spec R'.choose_spec a hq.1 ps
    (IsPullback.of_hasPullback q (row e 1)) H h₀ (pullback.lift_fst _ _ _).symm ?_
  intro i
  unfold a verticalAdjunction
  apply columnTest

end
end HigherToposTheory.ShiftSection
