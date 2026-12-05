# 归属说明：`assemble_module` 文件头扫描修复

- **组件路径**：[`scripts/assemble_module.py`](../../scripts/assemble_module.py)、[`tests/test_assemble_module.py`](../../tests/test_assemble_module.py)。
- **原始工具**：本仓既有拼装工具；原作者归属保留于 [`ATTRIBUTION.md`](../../ATTRIBUTION.md)。
- **本次贡献**：`@sdasdwcccs` 对既有工具的独立缺陷修复，采用 Apache-2.0 许可。按字符位置扫描嵌套文件头注释，保留注释结束同一行的声明与导入；拒绝未闭合的文件头注释，且失败时不覆盖输出。
- **上游兼容性**：保留既有过滤规则，删除归一化空白后与基文件真实导入完全相同的头部注释行，避免该情形触发上游 `local_check_proof`。这不是通用注释清洗器，最终输出仍须经过上游守卫检查。
- **测试与范围**：补充离线回归测试；不包含数学证明、新增公理或未验收任务内容。
- **评审致谢**：感谢 `@1942853632` 指出上游原文守卫的兼容性回归，感谢 `@JasperHuwww` 的独立复核及归属分片建议，详见 [PR #248](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/248)。
- **模型与工具**：GPT-6；上下文未提供可核实的精确变体或部署版本。使用 Codex 桌面应用；确切应用版本未取得。
- **人工复核范围**：目前未获得本次修订已经由人类逐行复核的确认。
